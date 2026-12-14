import imbrie.QAPairRadial
import imbrie.QFEtR5Frz

/-! # Concrete distance profile, including the left end bond -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAPair
variable {e : CD.Key} {S : Finset (QPT1Price.coords e)}

theorem together_of_closed (hc : QFEtR5Frz.CollarClosed e S) : Together S :=
  fun _ k hk hkn => hc ⟨k,hk,hkn⟩

end QAPair
