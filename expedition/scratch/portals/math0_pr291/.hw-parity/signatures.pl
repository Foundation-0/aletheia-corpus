use strict;
use warnings;
use utf8;
use open qw(:std :encoding(UTF-8));
my %params = (
  rootNumber_neg_one_vanishes => '{N : ℕ} {L : ℂ → ℂ} {w : ℂ} ',
  analyticOrderAt_ne_top => '{L : ℂ → ℂ} ',
  analyticOrderAt_Lambda => '{N : ℕ} {L : ℂ → ℂ} ',
  analyticOrder_parity => '{N : ℕ} {L : ℂ → ℂ} {w : ℂ} ',
  parity_iff => '{L : ℂ → ℂ} {w : ℂ} '
);
my %signatures;
for my $file (@ARGV) {
  local $/;
  open my $fh,'<',$file or die $!;
  my $source = <$fh>;
  while ($source =~ /^theorem (\w+) (.*?) := by/msg) {
    my ($name,$rest) = ($1,$2);
    my $ns = $file =~ /Parity/ ? 'Math0.HasseWeilParity' :
      $name =~ /^(?:modularity_rat|eulerAp_eq_LFunction)/ ? 'Math0.ModularityRat' :
      'WeierstrassCurve';
    my $extra = $params{$name} // '';
    if ($ns eq 'WeierstrassCurve') {
      $extra = '(E : WeierstrassCurve ℚ) ';
      $extra .= '[E.IsElliptic] ' unless $name eq 'eulerAp_eq_neg_coeff';
    }
    $rest =~ s/\s+/ /g;
    $rest =~ s/([\)\]]) : /$1, / or die $name;
    $signatures{$name} = "#check (\@$ns.$name : ∀ $extra$rest)\n";
  }
}
print "import HasseWeilParityDraft\nimport ModularityRatDraft\nopen Math0.HasseWeilFE Math0.ModularityRat CongruenceSubgroup WeierstrassCurve Polynomial\n";
for (qw(analyticParity modularity_rat modularity_rat_all rootNumber_neg_one_vanishes analyticOrderAt_ne_top analyticOrderAt_Lambda analyticOrder_parity parity_iff eulerAp_eq_neg_coeff localPolynomial_variableChange eulerAp_variableChange eulerAp_good_integral eulerAp_of_goodReduction eulerAp_of_integral eulerAp_eq_LFunction)) {
  print (delete $signatures{$_} // die "$_\n");
}
die if %signatures;
