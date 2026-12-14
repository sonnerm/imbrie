import imbrie.QRS4CInv
import imbrie.QRS4FOK
import imbrie.QPT1Price
import imbrie.QUO2aRun

/-!
# Matching the atoms of two physical row histories

This comparison keeps each sample's own rotations. The metadata of
the completed pass suffice to match the atoms assigned at a given
birth. No estimate on the rotation matrices enters this step.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.PW QPT1Price QUO2aRun

namespace QARoster

section Row
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
  (x y : coords e → ℝ)

abbrev active (k : ℕ) : GState L :=
  QCRem.zR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x k

def pair : QUNv.TwoRun L :=
  { QRS4C.frzTwo F par' γ L e r (fun _ _ => false) (fun _ => 1) x y with
    R := ownAt F γ L e x
    R1 := ownAt F γ L e y }

theorem pair_ok (hx : QRS5P.RowReg F par' γ L e r x) (hy : QRS5P.RowReg F par' γ L e r y)
    : (pair F par' γ L e r x y).OK (jOf F.par e) := by
  let T := pair F par' γ L e r x y
  exact
    ⟨fun _ h => (QRS4F.okRun_of_reg hx T.R T.cn h.le).1,
     fun _ h => (QRS4F.okRun_of_reg hy T.R1 T.cn h.le).1,
     fun _ h => (QRS4F.okRun_of_reg hx T.R T.cn h.le).2.1,
     fun _ h => (QRS4F.okRun_of_reg hy T.R1 T.cn h.le).2.1,
     fun _ h => (QRS4F.okRun_of_reg hx T.R T.cn h.le).2.2,
     fun _ h => (QRS4F.okRun_of_reg hy T.R1 T.cn h.le).2.2⟩

end Row

end QARoster
