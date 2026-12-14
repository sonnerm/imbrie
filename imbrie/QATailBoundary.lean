import imbrie.QATailBracket
import imbrie.QATailTrail

/-! # Branches missing both selected cells are passive or too small to occur -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
local notation "O₀" => QRM7.repF F γ L ω j i
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L} {K : Finset (Fin L)}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}
variable {a b : ℕ} {p : List ℕ}
local notation "Y₀" => QPT2Cover.St F γ ω L j
local notation "K₀" => strip (QPT2Cover.St F γ ω L j) a b

structure Boundary (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) (τ : QPBXTC.CLEx L) (σ : QPBXT.SInfo L) (q : List ℕ)
    (a b : ℕ) : Prop extends Trail F γ ω L j i t τ σ q ∅ where
  key : a ∈ QRM7.zcells F γ L ω j i (q ++ [0])
  other : b ∉ QRM7.zcells F γ L ω j i (q ++ [0])
  wall : Barrier (QRM7.repF F γ L ω j i) a b
  band_sites : ∀ y ∈ strip (QPT2Cover.St F γ ω L j) a b, Inside (QPBXY.rootT F γ L ω j i)
    (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)) (QRM7.repF F γ L ω j i) σ y

theorem principal_subset (T : QUBxTree.AT) (ρ : ℕ → ℕ) (p : List ℕ) :
    (QUY1Tree.below T (p ++ [0])).biUnion (QUY1Tree.leafCells T ρ) ⊆ QRL6V2C.nodeCells T ρ p := by
  intro u hu
  obtain ⟨l,hl,h⟩ := Finset.mem_biUnion.mp hu
  exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_union_left _ hl,h⟩

theorem Boundary.small_branch (d : Boundary F γ ω L j i t τ σ q a b)
    (coef : QRM7.QCurrentTail.CoefficientAt T₀ p) (ha : a ∉ QRM7.zcells F γ L ω j i p)
    (hb : b ∉ QRM7.zcells F γ L ω j i p)
    {y : Fin L} (hy : y ∈ K₀) (hm : ρ₀ y.val ∈ QRM7.zcells F γ L ω j i p) :
    (QUY1Tree.msub T₀ p : ℝ) < 19/78 * σ.grade := by
  have hr := trapped (QRM7.QCurrentTail.actual_coefficient_interval d.legal d.fail.1 coef) ha hb hm
    (Finset.mem_filter.mp hy).2
  have hz : QRM7.zpl F γ L ω j i p = 0 :=
    Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr (hr.trans d.wall.repeated))
  exact QRM7.QCurrentTail.actual_zero_coefficient_small d.legal d.fail.1 d.small coef hz hm (d.band_sites y hy).2

theorem Boundary.sibling (d : Boundary F γ ω L j i t τ σ q a b)
    (coef : QRM7.QCurrentTail.CoefficientAt T₀ p) (ha : a ∉ QRM7.zcells F γ L ω j i p)
    {A : Op L} (hs : MFI.SupportedOn (QRM7.QCurrentTail.cellSites Y₀ (QRM7.zcells F γ L ω j i p)) A)
    (pay : (QUY1Tree.msub T₀ p : ℝ) < 19/78 * σ.grade → QFClsPin.BlkD K₀ A) :
    Signal Y₀ a b (QRM7.zcells F γ L ω j i p) A := by
  refine ⟨QRM7.QCurrentTail.actual_coefficient_interval d.legal d.fail.1 coef,hs,?_,fun h => False.elim (ha h)⟩
  intro hb
  by_cases hd : Disjoint K₀ (QRM7.QCurrentTail.cellSites Y₀ (QRM7.zcells F γ L ω j i p))
  · exact Seed.block hs hd
  obtain ⟨y,hy,hm⟩ := Finset.not_disjoint_iff.mp hd
  exact pay (d.small_branch coef ha hb hy (Finset.mem_filter.mp hm).2)

theorem Boundary.generator (d : Boundary F γ ω L j i t τ σ q a b)
    {e : QPBXTC.CEx L} {m : ℕ} {s : QPBXTC.CLEx L}
    (hg : Seed.Info Y₀ T₀ p e m)
    (hd : Disjoint (QRL6V2C.nodeLv T₀ q) (QRL6V2C.nodeLv T₀ p))
    (hm : 19/78 * (σ.grade : ℝ) ≤ m)
    (hv : s ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) e) :
    Signal Y₀ a b (QRL6V2C.nodeCells T₀ ρ₀ p) (QPBXTC.CLEx.lEvalC s) := by
  have hs := hg.sites cut s hv
  have ha : a ∉ QRL6V2C.nodeCells T₀ ρ₀ p :=
    fun h => d.wall.inner (shared hd (principal_subset _ _ q d.key) h)
  refine ⟨hg.interval,hs,?_,fun h => False.elim (ha h)⟩
  intro hb
  apply Seed.block hs
  refine Finset.disjoint_left.mpr ?_
  intro y hy hy'
  have hu := (Finset.mem_filter.mp hy').2
  have hr := (trapped hg.interval ha hb hu (Finset.mem_filter.mp hy).2).trans d.wall.repeated
  obtain ⟨c,hc⟩ := hg.exists_cell
  have zero : QRM7.zpl F γ L ω j i (p ++ [0]) = 0 :=
    Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr ((principal_subset _ _ p).trans hr))
  have eq := QRM7.QCurrentTail.projC_constant_on_repeated_interval hg.interval hr (principal_subset _ _ p hc) hu
  have small := QRM7.QCurrentTail.actual_zero_coefficient_small d.legal d.fail.1 d.small hg.coef zero hc
    (eq.symm ▸ (d.band_sites y hy).2)
  have floor : (m : ℝ) ≤ (QUY1Tree.msub T₀ (p ++ [0]) : ℝ) := by exact_mod_cast hg.floor
  exact (not_lt_of_ge (hm.trans floor)) small

end QATail
