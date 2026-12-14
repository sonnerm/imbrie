import imbrie.QATailGenSites
import imbrie.QATailOverlap
import imbrie.QRL6V2C
import imbrie.QUY1Tree
import imbrie.QPT2Cover
import imbrie.QRM7
import imbrie.QRM7W9G
import imbrie.QCurrentTailFrontier
import imbrie.QCurrentTailIntervals

/-! # A sibling generator with a large principal misses the projected interior -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QRL6V2C QUY1Tree QPT2Cover QRM7

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => rootCell (St F γ ω L j)
local notation "O₀" => repF F γ L ω j i
open QRM7.QCurrentTail

theorem leaves_below {T : QUBxTree.AT} {p l : List ℕ} (hl : l ∈ nodeLv T p) : l ∈ lpos T := by
  rcases Finset.mem_union.mp hl with h | h <;> exact (Finset.mem_filter.mp h).1

theorem shared {p : List ℕ} (hd : Disjoint (nodeLv T₀ q) (nodeLv T₀ p))
    {u : ℕ} (ha : u ∈ nodeCells T₀ ρ₀ q) (hb : u ∈ nodeCells T₀ ρ₀ p) : u ∈ O₀ := by
  obtain ⟨l,hl,hu⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨r,hr,hv⟩ := Finset.mem_biUnion.mp hb
  by_contra hn
  have eq : l = r := nrep_unique hn (leaves_below hl) (leaves_below hr) hu hv
  exact Finset.disjoint_left.mp hd hl (eq.symm ▸ hr)

theorem avoid {t : ShellIx (St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hf : CapFail F γ L ω j i t)
    (hs : QRL6.ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ)
    (hne : (below T₀ (q ++ [0])).Nonempty) (he : ECoef F γ L ω j i t τ σ)
    {p : List ℕ} {e : QPBXTC.CEx L} {m : ℕ}
    (hg : Seed.Info (St F γ ω L j) T₀ p e m)
    (hd : Disjoint (nodeLv T₀ q) (nodeLv T₀ p))
    (hm : 19/78 * (σ.grade : ℝ) ≤ m) {u : ℕ}
    (hin : Inner ρ₀ O₀ σ (projC O₀ u)) : u ∉ nodeCells T₀ ρ₀ p := by
  intro hu
  have hr := repeated_of_inner h hf hs hne hg.interval (fun _ => shared hd) hu hin
  have subP : zcells F γ L ω j i (p ++ [0]) ⊆ nodeCells T₀ ρ₀ p := by
    intro v hv
    obtain ⟨l,hl,hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_union_left _ hl,hv⟩
  obtain ⟨d,hpd⟩ := hg.exists_cell
  have zero : zpl F γ L ω j i (p ++ [0]) = 0 :=
    Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr (subP.trans hr))
  have eq := projC_constant_on_repeated_interval hg.interval hr (subP hpd) hu
  have small := actual_zero_coefficient_small h hf.1 he hg.coef zero hpd (eq.symm ▸ hin.hull)
  have hb : (m : ℝ) ≤ (msub T₀ (p ++ [0]) : ℝ) := by exact_mod_cast hg.floor
  exact (not_lt_of_ge (hm.trans hb)) small

end QATail
