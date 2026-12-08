# paper/.latexmkrc
# Cross-platform relative resolution for vendored Springer Nature style files
# (paper/styles/springer/) from paper/ CWD, repo-root -cd, or repo-root -outdir,
# enforcing deterministic PDF timestamps/IDs and disabling shell-escape.

use File::Spec;

$ENV{'SOURCE_DATE_EPOCH'} = '1704067200' unless defined $ENV{'SOURCE_DATE_EPOCH'};
$ENV{'FORCE_SOURCE_DATE'} = '1';

my $here_springer = File::Spec->rel2abs(File::Spec->catdir('.', 'styles', 'springer')) . '//';
my $sub_springer  = File::Spec->rel2abs(File::Spec->catdir('.', 'paper', 'styles', 'springer')) . '//';
my $sub_paper     = File::Spec->rel2abs(File::Spec->catdir('.', 'paper')) . '//';
my $here_dir      = File::Spec->rel2abs('.') . '//';

ensure_path('TEXINPUTS', $here_springer);
ensure_path('TEXINPUTS', $sub_springer);
ensure_path('TEXINPUTS', $sub_paper);
ensure_path('BSTINPUTS', $here_springer);
ensure_path('BSTINPUTS', $sub_springer);
ensure_path('BIBINPUTS', $here_dir);
ensure_path('BIBINPUTS', $sub_paper);

$pdf_mode        = 1;
$postscript_mode = 0;
$dvi_mode        = 0;
$bibtex_use      = 2;
$pdflatex        = 'pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error %O %S';
