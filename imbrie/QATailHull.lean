import imbrie.QRL6V2C2
import imbrie.QRM7

/-! # Footprint and root booking for every site on a projected tail -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QRL6V2C QRM7

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
local notation "O₀" => repF F γ L ω j i

theorem subroot {c : ℕ} (h : c ∈ nodeCells T₀ ρ₀ q) : c ∈ QUY1Tree.rootCells T₀ ρ₀ := by
  obtain ⟨l,hl,hc⟩ := Finset.mem_biUnion.mp h
  refine Finset.mem_biUnion.mpr ⟨l, ?_, hc⟩
  rcases Finset.mem_union.mp hl with hl|hl <;> exact (Finset.mem_filter.mp hl).1

theorem strict_inside {O A : Finset ℕ} {a b d : ℕ} (hi : IsIv (· ∈ A))
    (ha : a ∈ A) (hb : b ∈ A) (hl : projC O a < projC O d) (hr : projC O d < projC O b) :
    d ∈ A :=
  hi a b d ha hb (le_of_not_ge fun h => hl.not_ge (projC_mono O h))
    (le_of_not_ge fun h => hr.not_ge (projC_mono O h))

def Inside (T : QUBxTree.AT) (ρ : ℕ → ℕ) (O : Finset ℕ) (σ : QPBXT.SInfo L) (y : Fin L) : Prop :=
  ρ y.val ∈ QUY1Tree.rootCells T ρ ∧ QRL6.ProjHull ρ O σ (projC O (ρ y.val))

theorem Inside.repeated {y : Fin L} (hy : ρ₀ y.val ∈ O₀)
    (hu : QRL6.ProjHull ρ₀ O₀ σ (projC O₀ (ρ₀ y.val))) :
    Inside T₀ ρ₀ O₀ σ y := ⟨(Finset.mem_filter.mp hy).1,hu⟩

variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx}
  (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
  (hf : QPT2Cover.CapFail F γ L ω j i t)
  (hs : QRL6.ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ)
  (hne : (QUY1Tree.below (QPBXY.rootT F γ L ω j i) (q ++ [0])).Nonempty)
include h hf hs hne

theorem footprint {x : ℤ} (hx : QPBXTCCls.FootN σ x) : ρ₀ x.toNat ∈ nodeCells T₀ ρ₀ q := by
  obtain ⟨I,hI,hx⟩ := hx
  obtain ⟨hi, hw⟩ := cellIvStmt_of_legal h L ω j i t hf q σ hs hne
  obtain ⟨⟨a,ha,hax⟩, b,hb,hxb⟩ := hw I hI x hx
  exact hi _ _ _ ha hb hax hxb

theorem between {y : Fin L} {a b : ℕ} (ha : QRL6.ProjHull ρ₀ O₀ σ a)
    (hb : QRL6.ProjHull ρ₀ O₀ σ b)
    (hl : a < projC O₀ (ρ₀ y.val)) (hr : projC O₀ (ρ₀ y.val) < b) : Inside T₀ ρ₀ O₀ σ y := by
  obtain ⟨l,_,h₁,_,hle,_⟩ := ha
  obtain ⟨_,r,_,h₂,_,hre⟩ := hb
  have hi := (cellIvStmt_of_legal h L ω j i t hf q σ hs hne).1
  exact ⟨subroot (strict_inside (O := O₀) hi (footprint h hf hs hne h₁)
    (footprint h hf hs hne h₂) (hle.trans_lt hl) (hr.trans_le hre)),
    l,r,h₁,h₂,hle.trans hl.le,hr.le.trans hre⟩

end QATail
