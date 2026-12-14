import imbrie.FCStart
import imbrie.I1TCover

/-!
# FCC3Start · start lemmas for the canonical formal start `fstartY` (item C3)

Skeleton identity for positive terms (`posTermYm_sk`), physical conjugation at `startStYm`
(`phys_startStYm`), and table coherence `tabCoh_startY` for `fstartY`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.FC

open MBL Matrix ImbrieModel PX.RS I1TCover
open Birth.Stage (Numerics)

theorem posTermYm_sk (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ)
    (i : I1ZDefs.PosIdxR (sOutYm P μ o L)) :
    I1ZSkel.skOf (posTermYm P n μ ω o L i) = (I1ZDefs.posRT _ i).sk :=
  (outRelYm P n μ ω o L).diag.get _

theorem phys_startStYm (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ)
    (plus : Config L) (X : Op L) : I1OpPhys.phys (startStYm P n μ ω o L plus) X = X := by
  show star ((BHComponents.gates ((Partition.single L).parts fun _ => (1 : unitaryGroup (Config L) ℂ)) :
    unitaryGroup (Config L) ℂ) : Op L) * X * ((BHComponents.gates ((Partition.single L).parts
      fun _ => (1 : unitaryGroup (Config L) ℂ)) : unitaryGroup (Config L) ℂ) : Op L) = X
  rw [gates_one]
  simp only [OneMemClass.coe_one, star_one, one_mul, mul_one]

theorem tabCoh_startY (P : PX.Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (L : ℕ) (plus : Config L) (F : PP.Reg) (hF : F.cores = []) :
    TabCoh (I1OpStep.strip (fstartY P n μ ω o L plus)).st F where
  reg := fun j K ρ hj => by rcases j with b | i <;> cases hj
  ex := fun Pc hPc => by rw [hF] at hPc; exact absurd hPc List.not_mem_nil
  uniq := fun j _ K hj => by
    obtain ⟨ρ, hρ⟩ := hj
    rcases j with b | i <;> cases hρ

end PX.FC
