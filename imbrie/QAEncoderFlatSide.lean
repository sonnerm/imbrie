import imbrie.QAEncoderChainSpan
import imbrie.QAEncoderFlatMeter
import imbrie.QAEncoderChain
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPBXEncG
import imbrie.QPCodexCellRule
import imbrie.QPBXEncFChkFix
import imbrie.QREBRot

/-! Price one rotation chain by its first displacement and the shared
clock tariff along all subsequent displacements. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL QPBXT QPBXEncF QPBXEncG QPCodex.CellRule QPBXEncFChk QREBRot

namespace QAEncoder.Flat.Tariff
open Meter (Frame)
open Chain
variable {L : ℕ}

structure Paid (f : Frame L) (pay : List ℕ → ℝ) : Prop where
  birth : ∀ p (V : Op L) S z z' b, atP f.root p = some (.un (.conj V) S z z' b) →
    ndS V ⊆ img (((f.clk p).map f.N).getD ∅)
  nonneg : ∀ p, 0 ≤ pay p
  side : ∀ (p : List ℕ) (c : ℤ) (A ch D : Finset ℤ),
    A ⊆ img (((f.clk p).map f.N).getD ∅) → ch ⊆ A → ch ⊆ D → ch ⊆ f.U ∩ img (f.cells p) →
      (QPBXFlowBits.bitsL (chainP c A ch) : ℝ) ≤ Digits.size (insert c D) + pay p

theorem paid (f : Frame L) (W : Finset (Fin L)) (j : ℕ)
    (hb : ∀ p (V : Op L) S z z' b, atP f.root p = some (.un (.conj V) S z z' b) →
    ndS V ⊆ img (((f.clk p).map f.N).getD ∅))
    (hu : f.U = img W)
    (hc : ∀ p s, f.clk p = some s → s < j)
    (hn : ∀ s, Nearby s (img W ∩ img (f.N s)) (img (runsMeet (f.N s) W))) :
    Paid f (bill f.clk f.cells f.N W j) where
  birth := hb
  nonneg := bill_nonneg _ _ _ _ _
  side := by
    intro p c A ch D hBirth hA hD hch
    rw [bitsL_chainP hA]
    have hs := pairwise_sort (lead A ch) (· ≤ ·)
    have hm : ∀ z ∈ (lead A ch).sort, z ∈ ch :=
      fun _ hz => lead_sub A ch ((mem_sort _).mp hz)
    generalize (lead A ch).sort = xs at hs hm ⊢
    cases xs with
    | nil =>
      rw [gapBits,Nat.cast_zero]
      exact add_nonneg (Nat.cast_nonneg _) (bill_nonneg _ _ _ _ _ _)
    | cons x xs =>
      have hx := hm x List.mem_cons_self
      have hfirst := Anchors.gap (show x ∈ insert c D from mem_insert_of_mem (hD hx)) (mem_insert_self c D)
      rw [gapBits,Nat.cast_add]
      refine add_le_add (by exact_mod_cast hfirst) ?_
      have hcell := hA.trans hBirth
      cases he : f.clk p with
      | none =>
        rw [he] at hcell
        obtain ⟨u,hu',_⟩ := QPBXBitsGeo.mem_img'.mp (hcell hx)
        exact (notMem_empty _ hu').elim
      | some s =>
        rw [he] at hcell
        have hloc : ch ⊆ img W ∩ img (f.N s) := by
          intro z hz
          exact mem_inter.mpr ⟨hu ▸ (mem_inter.mp (hch hz)).1,hcell hz⟩
        have hnear : Nearby s ch (img (runsMeet (f.N s) W)) :=
          fun a ha b hb => hn s a (hloc ha) b (hloc hb)
        have hspan (a) (ha : a ∈ ch) (b) (hb : b ∈ ch) :
            Ico a b ⊆ (Chain.window W).filter (fun z => Passes f.clk f.cells s z p) := by
          intro z hz
          refine mem_filter.mpr ⟨window_contains (mem_inter.mp (hloc ha)).1 (mem_inter.mp (hloc hb)).1 hz,
            he,a,(mem_inter.mp (hch ha)).2,b,(mem_inter.mp (hch hb)).2,hz⟩
        apply (ordered hnear _ hspan x xs hs hm).trans
        unfold bill
        refine le_trans ?_ (single_le_sum (f := fun r =>
          ∑ z ∈ (Chain.window W).filter (fun z => Passes f.clk f.cells r z p),
            tariff r (img (runsMeet (f.N r) W)) z)
          (fun _ _ => sum_nonneg (fun _ _ => tariff_nonneg _ _ _))
          (mem_range.mpr (hc _ _ he)))
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => tariff_nonneg _ _ _)

theorem Paid.masked {f : Frame L} {pay : List ℕ → ℝ} (h : Paid f pay)
    {p : List ℕ} {T : Op L} {S z z' a}
    (hp : atP f.root p = some (.un (.conj T) S z z' a))
    (c : ℤ) (ch : Finset ℤ) :
    let D := mask T (f.cells p) f.U (img S ∪ reachF f.U a)
    let J := ch \ ((atP f.root p).map (dropped (f.cells p) f.U)).getD ∅
    (QPBXFlowBits.bitsL (chainP c (ndS T) (J ∩ (f.U ∩ ndS T))) : ℝ) ≤ Digits.size (insert c D) + pay p := by
  intro D J
  have hs : J ∩ (f.U ∩ ndS T) ⊆ D := by
    simp only [J,D,hp,Option.map_some,Option.getD_some,mask,dropped]
    intro x hx
    simp only [mem_inter,mem_sdiff] at hx ⊢
    exact ⟨hx.2, not_not.mp fun hk => hx.1.2 ⟨hx.2, hk⟩⟩
  refine h.side _ _ _ _ _ (h.birth _ _ _ _ _ _ hp) (inter_subset_right.trans inter_subset_right) hs ?_
  intro x hx
  obtain ⟨hx',hx''⟩ := mem_inter.mp (hs hx)
  obtain ⟨y,hy,rfl⟩ := QPBXBitsGeo.mem_img'.mp hx''
  exact mem_inter.mpr ⟨(mem_inter.mp hx').1,
    QPBXBitsGeo.mem_img'.mpr ⟨y,(mem_filter.mp hy).1,rfl⟩⟩

end QAEncoder.Flat.Tariff
