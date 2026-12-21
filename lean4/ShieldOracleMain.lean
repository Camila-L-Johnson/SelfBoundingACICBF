/-
ShieldOracleMain.lean
=====================
Standalone executable entrypoint (`lake exe shield_oracle`) exercising the
kernel-verified computable `checkConfigCert` certificate checker and
`ExecShieldState` runtime state machine from `SelfBoundingACICBF.ExecutableShield`.

Subcommands:
  1. `shield_oracle cert <15 RatConfig args> <q_lb>`
     Emits JSON with exact rational verification results.
  2. `shield_oracle sim <15 RatConfig args> <q_lb>`
     Reads tick lines `<h_val> <simplex_feasible:0|1> <ack_count> <breach_count> <eta>`
     from stdin and emits JSON with `cert_ok` plus the exact per-tick trace.

RatConfig argument order (15 args):
  a_max g_aci a_tgt_num a_tgt_den g_act g_bak B_max m_buf h_floor d_a d_h tau_d tau_act M h_handoff
-/

import SelfBoundingACICBF.ExecutableShield

open SelfBoundingACICBF

private def parseInt? (s : String) : Option Int :=
  let t := s.trimAscii.toString
  if t.startsWith "-" then
    match (t.drop 1).toNat? with
    | some n => some (-Int.ofNat n)
    | none => none
  else
    match t.toNat? with
    | some n => some (Int.ofNat n)
    | none => none

private def parseRat? (s : String) : Option ℚ :=
  let t := s.trimAscii.toString
  match t.splitOn "/" with
  | [nStr] =>
    match parseInt? nStr with
    | some n => some (n : ℚ)
    | none => none
  | [nStr, dStr] =>
    match parseInt? nStr, dStr.trimAscii.toString.toNat? with
    | some n, some d =>
      if d == 0 then none else some ((n : ℚ) / (d : ℚ))
    | _, _ => none
  | _ => none

private def ratToStr (q : ℚ) : String :=
  if q.den == 1 then s!"{q.num}" else s!"{q.num}/{q.den}"

private def modeToStr : CompositeMode → String
  | CompositeMode.simplex => "simplex"
  | CompositeMode.staging => "staging"
  | CompositeMode.aci => "aci"

private def parseConfigAndQ (args : List String) : Option (RatConfig × ℚ) :=
  match args with
  | [aMaxS, gAciS, aTgtNumS, aTgtDenS, gActS, gBakS, bMaxS, mBufS, hFlS, dAS, dHS,
     tauDS, tauActS, mS, hHoS, qLbS] => do
    let a_max ← parseRat? aMaxS
    let g_aci ← parseRat? gAciS
    let a_tgt_num ← aTgtNumS.trimAscii.toString.toNat?
    let a_tgt_den ← aTgtDenS.trimAscii.toString.toNat?
    let g_act ← parseRat? gActS
    let g_bak ← parseRat? gBakS
    let B_max ← parseRat? bMaxS
    let m_buf ← parseRat? mBufS
    let h_floor ← parseRat? hFlS
    let d_a ← parseRat? dAS
    let d_h ← parseRat? dHS
    let tau_d ← tauDS.trimAscii.toString.toNat?
    let tau_act ← tauActS.trimAscii.toString.toNat?
    let M ← mS.trimAscii.toString.toNat?
    let h_handoff ← parseRat? hHoS
    let q_lb ← parseRat? qLbS
    return ({
      a_max := a_max
      g_aci := g_aci
      a_tgt_num := a_tgt_num
      a_tgt_den := a_tgt_den
      g_act := g_act
      g_bak := g_bak
      B_max := B_max
      m_buf := m_buf
      h_floor := h_floor
      d_a := d_a
      d_h := d_h
      tau_d := tau_d
      tau_act := tau_act
      M := M
      h_handoff := h_handoff
    }, q_lb)
  | _ => none

private def runSimLoop (c : RatConfig) (lines : List String) : Except String (List String) := do
  let mut st := execInitShield c
  let mut rows : List String := []
  let mut tick : Nat := 0
  for rawLn in lines do
    let ln := rawLn.trimAscii.toString
    if ln.isEmpty then
      continue
    let toks := (ln.splitOn " ").filter (fun t => !t.isEmpty)
    match toks with
    | [hS, sfS, ackS, brS, etaS] =>
      let some hVal := parseRat? hS | throw s!"Invalid h_val at tick {tick}: {hS}"
      let sf : Bool ←
        if sfS == "1" || sfS == "true" then pure true
        else if sfS == "0" || sfS == "false" then pure false
        else throw s!"Invalid simplex_feasible at tick {tick}: {sfS}"
      let some ackC := ackS.toNat? | throw s!"Invalid ack_count at tick {tick}: {ackS}"
      let some brC := brS.toNat? | throw s!"Invalid breach_count at tick {tick}: {brS}"
      let some etaVal := parseRat? etaS | throw s!"Invalid eta at tick {tick}: {etaS}"
      let (stMid, modeOut, actOut) := execStepDispatch c st hVal sf
      if brC > ackC then
        throw s!"Invalid ACK counts at tick {tick}: breach_count={brC} exceeds ack_count={ackC}"
      if ackC > stMid.in_flight then
        throw s!"Invalid ACK count at tick {tick}: ack_count={ackC} exceeds in_flight={stMid.in_flight}"
      if decide (etaVal < -c.d_a) || decide (c.d_a < etaVal) then
        throw s!"Invalid perturbation at tick {tick}: |eta| exceeds d_a"
      let stPost := execSettleTick c stMid ackC brC etaVal
      let eObsPost := execEObs c stPost
      let row :=
        "{\"t\":" ++ toString tick ++
        ",\"mode\":\"" ++ modeToStr modeOut ++ "\"" ++
        ",\"act\":" ++ toString actOut ++
        ",\"post_mode\":\"" ++ modeToStr stPost.mode ++ "\"" ++
        ",\"in_flight\":" ++ toString stPost.in_flight ++
        ",\"a_conf\":\"" ++ ratToStr stPost.a_conf ++ "\"" ++
        ",\"e_obs\":\"" ++ ratToStr eObsPost ++ "\"" ++
        ",\"lag_fault\":" ++ (if stPost.lag_fault then "true" else "false") ++ "}"
      rows := rows ++ [row]
      st := stPost
      tick := tick + 1
    | _ =>
      throw s!"Expected 5 tokens per tick line at tick {tick}, got: {ln}"
  return rows

def main (args : List String) : IO UInt32 := do
  match args with
  | "cert" :: rest =>
    match parseConfigAndQ rest with
    | none =>
      IO.eprintln "Usage: shield_oracle cert <15 RatConfig args> <q_lb>"
      return 2
    | some (c, q_lb) =>
      let ok := checkConfigCert c q_lb
      let phiUb := c.phiUpperRat q_lb
      let hHoMin := c.h_floor_reactive + c.B_max * phiUb
      let out :=
        "{\"cmd\":\"cert\"" ++
        ",\"cert_ok\":" ++ (if ok then "true" else "false") ++
        ",\"a_eff\":\"" ++ ratToStr c.a_eff ++ "\"" ++
        ",\"beta\":\"" ++ ratToStr c.beta ++ "\"" ++
        ",\"h_floor_reactive\":\"" ++ ratToStr c.h_floor_reactive ++ "\"" ++
        ",\"m_eff\":\"" ++ ratToStr c.m_eff ++ "\"" ++
        ",\"phi_upper_rat\":\"" ++ ratToStr phiUb ++ "\"" ++
        ",\"h_handoff_min_rat\":\"" ++ ratToStr hHoMin ++ "\"}"
      IO.println out
      return 0
  | "sim" :: rest =>
    match parseConfigAndQ rest with
    | none =>
      IO.eprintln "Usage: shield_oracle sim <15 RatConfig args> <q_lb>"
      return 2
    | some (c, q_lb) =>
      let ok := checkConfigCert c q_lb
      let stdin ← IO.getStdin
      let content ← stdin.readToEnd
      let lines := content.splitOn "\n"
      match runSimLoop c lines with
      | .error msg =>
        IO.eprintln s!"SIM ERROR: {msg}"
        return 1
      | .ok rows =>
        let traceJson := "[" ++ String.intercalate "," rows ++ "]"
        let out :=
          "{\"cmd\":\"sim\"" ++
          ",\"cert_ok\":" ++ (if ok then "true" else "false") ++
          ",\"ticks\":" ++ toString rows.length ++
          ",\"trace\":" ++ traceJson ++ "}"
        IO.println out
        return 0
  | _ =>
    IO.eprintln "Usage: shield_oracle <cert|sim> <15 RatConfig args> <q_lb>"
    return 2
