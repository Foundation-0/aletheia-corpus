use strict;
my %seen;
sub dep {
  my ($m) = @_;
  return if $seen{$m}++;
  my @deps;
  open my $in, "<", ($m =~ /^OAI/ ? "$ENV{K}/$m.lean" : "$m.lean") or die "$m $!";
  while (<$in>) {
    if (/^\s*(?:public )?(?:meta )?import (?:all )?(OAI\.[\w.]+)/) {
      my $d = $1; $d =~ tr{.}{/};
      push @deps, "lib/$d.olean"; dep($d);
    }
  }
  print "lib/$m.olean: @deps\n";
}
for (@ARGV) {dep($_)};
