import imbrie.QCurrentTailFrontier
import imbrie.QFClsW9
import imbrie.QUY1Tree

/-! # The maximal zero coefficients give the leaf groups for the tail alternative -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QUY1Tree QRM7.QCurrentTail QFClsW9

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => rootCell (QPT2Cover.St F γ ω L j)
local notation "O₀" => QRM7.repF F γ L ω j i
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}

def point (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (A : Finset (List ℕ)) : ℕ :=
  let B := A.biUnion (leafCells (QPBXY.rootT F γ L ω j i) (rootCell (QPT2Cover.St F γ ω L j)))
  if h : B.Nonempty then QRM7.projC (QRM7.repF F γ L ω j i) (B.min' h) else 0

theorem groups :
    ZGroupFam F γ L ω j i ((maxZeroCoef F γ L ω j i).image (below T₀)) := by
  obtain ⟨_,inc,zero⟩ := maxZeroCoef_zsFam i
  refine ⟨?_,?_,?_⟩
  · intro A hA
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hA
    exact below_sub _ q
  · intro A hA B hB hAB
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    have hpq : p ≠ q := fun h => hAB (by rw [h])
    exact below_disjoint _ (inc p hp q hq hpq) (inc q hq p hp hpq.symm)
  · intro A hA
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hA
    exact zero q hq

theorem group (he : ¬ ECoef F γ L ω j i t τ σ) :
    ∃ A ∈ (maxZeroCoef F γ L ω j i).image (below T₀),
      QRL6.ProjHull ρ₀ O₀ σ (point F γ L ω j i A) ∧
      (σ.grade : ℝ) ≤ 78/19 * (gMass F γ L ω j i A : ℝ) := by
  obtain ⟨p,hp,hpt,hm⟩ := not_not.mp he
  refine ⟨_, Finset.mem_image_of_mem (below T₀) hp,hpt,?_⟩
  obtain ⟨x,hx,_⟩ := (mem_maxZeroCoef.mp hp).2.1
  unfold gMass
  rw [← msub_eq_sum hx]
  exact hm

end QATail
