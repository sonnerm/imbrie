import imbrie.FullVolumeRun
import imbrie.FullVolumeStatement

/-! # Full Stage B at fixed coupling -/

namespace ImbrieModel

/-- Every finite volume has a dressed-spin frame at the common
double-exponentially small conservation density. -/
theorem fullVolumeIndependentStatement (P : DisorderLaw) : FullVolumeIndependentStatement P :=
  fullVolumeIndependentStatement_of_eventually_families P (Multiscale.FullVolume.eventually_families P)

/-- The same frame achieves whole-box error at most the reciprocal of the
box length through the full double-exponential cutoff. -/
theorem fullStageBStatement (P : DisorderLaw) : FullStageBStatement P :=
  (fullVolumeIndependentStatement P).toFullStageBStatement

end ImbrieModel
