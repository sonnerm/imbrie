import imbrie.QFEcMod

/-! # Paying the spatial profile along retained words

Every letter can be reached from one seed cell by following a chain
of earlier letters. Only the grades on this chain are needed. A
per-cell profile thus suffices for all word lengths.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW

namespace QAGauge
variable {L n m : ℕ} {A B : Type} {K : B → Finset (Fin n)} {tb : A → Finset (Fin n)}

def earlier (t : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j => j < i), t j

theorem earlier_le (t : Fin m → ℕ) {i : Fin m} {T : Finset (Fin m)}
    (hi : i ∈ T) (ht : ∀ j, j < i → j ∈ T) :
    earlier t i + t i ≤ ∑ j ∈ T, t j := by
  let U := Finset.univ.filter (fun j => j < i)
  have hn : i ∉ U := by simp [U]
  have hs : insert i U ⊆ T :=
    Finset.insert_subset hi (fun j hj => ht j (Finset.mem_filter.1 hj).2)
  rw [add_comm,earlier,← Finset.sum_insert hn]
  exact Finset.sum_le_sum_of_subset hs

theorem extent_word (v : I1QWord.WordT B A K tb) (d : Fin n → ℝ) (tg : A → ℕ)
    (sg : B → ℕ) (p : ℝ) (μ : A → ℝ)
    (hs : ∀ x ∈ K v.2.1.1, p ≤ d x + sg v.2.1.1)
    (ht : ∀ a, ∀ x ∈ tb a, ∀ y ∈ tb a, d x ≤ d y + tg a)
    (hu : ∀ a, ∀ x ∈ tb a, d x ≤ μ a) (i : Fin v.1) :
    p + tg (v.2.1.2 i) ≤ μ (v.2.1.2 i) + I1QWord.WordT.grade sg tg v := by
  let w := v.2.1.2
  let t := fun i => tg (w i)
  have step : ∀ i : Fin v.1, ∃ x ∈ tb (w i),
      p ≤ d x + sg v.2.1.1 + earlier t i := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      obtain ⟨x,hx⟩ := v.2.2.2 i
      obtain ⟨hx,hx'⟩ := Finset.mem_inter.1 hx
      refine ⟨x,hx,?_⟩
      rcases Finset.mem_union.1 hx' with hk|hj
      · exact (hs x hk).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.1 hj
        have hji := (Finset.mem_filter.1 hj).2
        obtain ⟨y,hy,hprev⟩ := ih j hji
        have hm : d y ≤ d x + t j := ht (w j) y hy x hxj
        have he : (earlier t j : ℝ) + t j ≤ earlier t i := by
          rw [← Nat.cast_add]
          exact Nat.cast_le.mpr (earlier_le t hj (fun a ha =>
            Finset.mem_filter.2 ⟨Finset.mem_univ _,ha.trans hji⟩))
        linarith only [hm,he,hprev]
  obtain ⟨x,hx,hp⟩ := step i
  have he : (earlier t i : ℝ) + t i ≤ ((∑ j, t j : ℕ) : ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (earlier_le t (Finset.mem_univ _) (fun _ _ => Finset.mem_univ _))
  have hm := hu (w i) x hx
  change p + (t i : ℝ) ≤ μ (w i) + ((sg v.2.1.1 + ∑ j, t j : ℕ) : ℝ)
  rw [Nat.cast_add]
  linarith only [hm,hp,he]

variable {P : Params} {Y : GState L} {ψ : Fin L → ℝ}
  {μ : QULocNF.AccN P Y.st (QUNv.lF P Y) → ℝ}

structure CellProfile (P : Params) (Y : GState L) (ψ : Fin L → ℝ)
    (μ : QULocNF.AccN P Y.st (QUNv.lF P Y) → ℝ) (d : Fin Y.st.part.n → ℝ) : Prop where
  ord : ∀ i, ∀ z ∈ (Y.st.ord.entry i).book,
    ψ (Y.st.ord.entry i).anchor ≤ d z + (Y.st.ord.entry i).grade
  pend : ∀ q, ∀ z ∈ (Y.st.pend.entry q).base,
    ψ (Y.st.pend.entry q).anchor ≤ d z + (Y.st.pend.entry q).grade
  res : ∀ i : QULocNF.SelN P Y.st, ∀ z ∈ Weak.base Y.st i.1,
    ψ (Y.st.ord.entry i.1).anchor ≤ d z + (Y.st.ord.entry i.1).grade
  cross : ∀ a, ∀ x ∈ QULocNF.tbN P Y.st (QUNv.lF P Y) a,
    ∀ y ∈ QULocNF.tbN P Y.st (QUNv.lF P Y) a,
    d x ≤ d y + QULocNF.tgN P Y.st (QUNv.lF P Y) a
  last : ∀ a, ∀ x ∈ QULocNF.tbN P Y.st (QUNv.lF P Y) a, d x ≤ μ a

theorem CellProfile.extent {d : Fin Y.st.part.n → ℝ} (h : CellProfile P Y ψ μ d) :
    QFEcMod.WExt P Y ψ μ := by
  refine ⟨fun v => ?_,fun v => ?_,fun v => ?_⟩
  · exact extent_word v d (QULocNF.tgN P Y.st (QUNv.lF P Y)) (fun i => (Y.st.ord.entry i.1.1).grade)
      _ μ (h.ord v.2.1.1.1.1) h.cross h.last
  · exact extent_word v d (QULocNF.tgN P Y.st (QUNv.lF P Y)) (fun q => (Y.st.pend.entry q).grade)
      _ μ (h.pend v.2.1.1) h.cross h.last
  · exact extent_word v d (QULocNF.tgN P Y.st (QUNv.lF P Y)) (fun i => (Y.st.ord.entry i.1).grade)
      _ μ (h.res v.2.1.1) h.cross h.last

end QAGauge
