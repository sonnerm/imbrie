import imbrie.QATailHull
import imbrie.QCurrentTailCells
import imbrie.QRM7

/-! # Any disjoint coefficient meeting the projected interior has small mass -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QRM7 QRM7.QCurrentTail

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
local notation "O₀" => repF F γ L ω j i

def Inner (ρ : ℕ → ℕ) (O : Finset ℕ) (σ : QPBXT.SInfo L) (u : ℕ) : Prop :=
  ∃ x z, QPBXTCCls.FootN σ x ∧ QPBXTCCls.FootN σ z ∧ piS ρ O x < u ∧ u < piS ρ O z

theorem Inner.hull {ρ : ℕ → ℕ} {O : Finset ℕ} {u : ℕ} (h : Inner ρ O σ u) :
    QRL6.ProjHull ρ O σ u := by
  obtain ⟨x,z,hx,hz,l,r⟩ := h
  exact ⟨x,z,hx,hz,l.le,r.le⟩

theorem subcells {u : ℕ} (hu : u ∈ QRL6V2C.nodeCells T₀ ρ₀ q) : u ∈ zcells F γ L ω j i q := by
  obtain ⟨l,hl,hc⟩ := Finset.mem_biUnion.mp hu
  refine Finset.mem_biUnion.mpr ⟨l,?_,hc⟩
  rcases Finset.mem_union.mp hl with hl|hl
  all_goals
    obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨hl,(List.prefix_append _ _).trans hp⟩

variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
  (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
  (hf : QPT2Cover.CapFail F γ L ω j i t)
  (hs : QRL6.ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ)
  (hne : (QUY1Tree.below (QPBXY.rootT F γ L ω j i) (q ++ [0])).Nonempty)
include h hf hs hne

theorem repeated_of_inner {B : Finset ℕ} (hi : QUPortLen.IvN B)
    (shared : ∀ d ∈ QRL6V2C.nodeCells T₀ ρ₀ q, d ∈ B → d ∈ O₀)
    {u : ℕ} (hu : u ∈ B) (hin : Inner ρ₀ O₀ σ (projC O₀ u)) : B ⊆ O₀ := by
  obtain ⟨x,z,hx,hz,h1,h2⟩ := hin
  have hi' := (QRL6V2C.cellIvStmt_of_legal h L ω j i t hf q σ hs hne).1
  have hA := footprint h hf hs hne hx
  have hB := footprint h hf hs hne hz
  apply interval_tail_overlap_repeated (fun x hx y hy z => hi' x y z hx hy)
    hi shared hA hB hu
  unfold piS at h1 h2
  exact ⟨.inl ⟨shared _ (strict_inside hi' hA hB h1 h2) hu,h1⟩,
    h2.trans_le (projC_mono O₀ (Nat.le_succ _))⟩

theorem sibling_small (he : ECoef F γ L ω j i t τ σ)
    {p : List ℕ} (hp : CoefficientAt T₀ p)
    (h1 : ¬ q <+: p) (h2 : ¬ p <+: q)
    {u : ℕ} (hu : u ∈ zcells F γ L ω j i p) (hin : Inner ρ₀ O₀ σ (projC O₀ u)) :
    (QUY1Tree.msub T₀ p : ℝ) < 19/78 * σ.grade := by
  have hz := repeated_of_inner h hf hs hne (actual_coefficient_interval h hf.1 hp)
    (fun d hd hd' => incomparable_cells_repeated h1 h2 (subcells hd) hd') hu hin
  exact actual_zero_coefficient_small h hf.1 he hp
    (Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hz)) hu hin.hull

end QATail
