import Navier

/-!
# UmbrellaImports witness (lane ABSORB-navier-1219, campaign ABSORB-1219, 2026-12-19)

Standalone elaboration surface — like `scripts/AuditAllAxioms.lean`, built by
`lake env lean scripts/UmbrellaImports.lean` and outside the Lake `globs =
["Navier", "Navier.**"]` library targets, so it is deliberately NOT an
import-cone member of the root (the module closure check scans `Navier/` only).

It reads five pinned statements of the Analysis pins that this commit's
`Navier.lean` legs wired in (ClusterCutGap, ForcingPatternPin, PeriodicGridPin,
PeriodicWindowPin, StokesHarmonicForcing) THROUGH the umbrella — this file does
not import them by name.  If any of those import legs is ever dropped from
`Navier.lean`, the `#check` lines below stop resolving and this file stops
compiling: the witness is the legs' consumer, not their restatement.

The five statements are the modules' own headline results; none is a
Navier--Stokes regularity or physical-energy claim (see each module's header
for its scope).  Raw `#print axioms` traces follow: each must stay inside
{propext, Classical.choice, Quot.sound}.
-/

#check Navier.Analysis.CutGap.rate_le_cut
#check Navier.Analysis.ForcingPatternPin.pairCurl_factor
#check Navier.Analysis.PeriodicGridPin.periodic_samples_eq_iff
#check Navier.Analysis.PeriodicWindowPin.return_ceiling_iff
#check Navier.Analysis.StokesHarmonicForcing.stationary_iff_harmonic_forcing_zero

#print axioms Navier.Analysis.CutGap.rate_le_cut
#print axioms Navier.Analysis.ForcingPatternPin.pairCurl_factor
#print axioms Navier.Analysis.PeriodicGridPin.periodic_samples_eq_iff
#print axioms Navier.Analysis.PeriodicWindowPin.return_ceiling_iff
#print axioms Navier.Analysis.StokesHarmonicForcing.stationary_iff_harmonic_forcing_zero
