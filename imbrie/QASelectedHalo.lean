import imbrie.QASelectedSep
import imbrie.QAStable
import imbrie.QAMultiCore
import imbrie.QARoster

/-! # A protected interval wide enough to include every site of the dilation -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS

namespace QAProtected
variable {γ : ℝ} {L : ℕ} {e : CD.Key} {r : QPRLK.RowKey''} {k : ℕ}
local notation "H₀" => QPRLT1.decH (Prod.fst (Prod.fst r))
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "b₀" => QALocalBirth.recOf k (QFEtM4.qOf r τ)
local notation "Y₀" => QAMultiCore.middle r τ
local notation "w₀" => QPRLT1.labL (Prod.snd (Prod.snd (Prod.snd (Prod.fst r))))

def buffer (I : PP.Iv) (k : ℕ) (z : ℤ) : Prop :=
  I.lo - 1000000 * (QPConstEx.aT (k+1) : ℤ) ≤ z ∧ z ≤ I.hi + 1000000 * (QPConstEx.aT (k+1) : ℤ)

variable {J : ℕ} {Q : PP.Iv} {j : ℕ} {z : Fin L}

theorem buffer_unique (P : DisorderLaw) (h : QAChoose.Selected J r k τ) (hreg : Register H₀ Q)
    (hz : buffer (I1OpStep.tB τ) k z.val) (hkj : k ≤ j) (hj : j < J)
    (ν : I1OpStep.TIx L (I1OpRun.birthsAt H₀ j)) (hm : z ∈ clip L (I1OpStep.tB ν)) :
    j = k ∧ z ∈ clip L (I1OpStep.tB τ) := by
  by_cases he : b₀ = QALocalBirth.recOf j (QFEtM4.qOf r ν)
  · have eq : I1OpStep.tB τ = I1OpStep.tB ν := congrArg FH.BirthRec.B he
    exact ⟨(congrArg FH.BirthRec.k he).symm,eq.symm ▸ hm⟩
  have hg : 10^16 * QPConstEx.aT (k+1) < (I1OpStep.tB τ).gap (I1OpStep.tB ν) :=
    gap_selected P h hreg hkj hj (List.get_mem _ ν.1) he
  have hn : QPPiv9b.Near (1000000 * (QPConstEx.aT (k+1) : ℤ)) (I1OpStep.tB τ) (I1OpStep.tB ν) := by
    obtain ⟨h1,h2⟩ := mem_clip.mp hm
    obtain ⟨h3,h4⟩ := hz
    constructor <;> omega
  have := QPPiv9b.gap_le_of_near hn (by positivity)
  omega

theorem buffer_stable (P : DisorderLaw) (h : QAChoose.Selected J r k τ) (hreg : Register H₀ Q)
    {F : QPRun.RuleFam} {par' : I1FRun.Params} {x y : QPT1Price.coords e → ℝ}
    (hz : buffer (I1OpStep.tB τ) k z.val) :
    z ∈ stable (QARoster.pair F par' γ L e r.1 x y) (k+1) J w₀ Y₀ := by
  apply (mem_stable _).mpr
  constructor
  · unfold QAMultiCore.middle
    split_ifs with hm
    · rfl
    by_contra he
    have had : z ∈ QUGCbStmt.chg r.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm he⟩
    obtain ⟨s,hs,ht,⟨ν,hn⟩,_⟩ := h.covered z had
    exact hm (buffer_unique P h hreg hz hs ht ν hn).2
  · intro s hs ht ν hn
    have := (buffer_unique P h hreg hz (Nat.le_of_succ_le hs) ht ν hn).1
    omega

end QAProtected
