import imbrie.CrowdedStage
import imbrie.ScaleRunBounds

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.CrowdedRun
open Birth.Geometry (Ival)
open RecordStage RecordStage.Words
open Prefix
variable {d : Setup} {L : ℕ}

/-! Geometric interfaces for occurrence outputs and their layer closure. -/

theorem occ_word_span (x : Occ d L b) (u : Disorder)
    (hL : 0 < L) (h : ScaleRun.SpanBound (x.term u)) :
    (x.word u).data.supp.ival.len ≤ 3 * (x.word u).data.paid := by
  have hh := ScaleRun.clipped_span d.o hL (x.term u) h
  simpa [Occ.word, Occ.record, ScaleRun.FullBox.footprint] using hh

theorem occ_word_span_of_short (x : Occ d L b) (u : Disorder)
    (hL : 0 < L) (h : Prefix.Inventory.Short (x.term u)) :
    (x.word u).data.supp.ival.len ≤ 3 * (x.word u).data.paid := by
  exact occ_word_span x u hL (ScaleRun.prefix_span _ h)

theorem comm_word_span (g : Occ d L true) (x : Occ d L false) (u : Disorder)
    (j : ℕ) (hjoin : Prefix.Joins (g.term u).visit (x.term u).visit)
    (hg : ScaleRun.SpanBound (g.term u))
    (hx : ScaleRun.SpanBound (x.term u)) (hL : 0 < L) :
    ((Occ.comm g x j).word u).data.supp.ival.len ≤
      3 * ((Occ.comm g x j).word u).data.paid := by
  apply occ_word_span (Occ.comm g x j) u hL
  exact ScaleRun.bracket_span _ _ hjoin hg hx

theorem layer_term_span (u : Disorder) (j : ℕ) (gs : List (Producer.G d L))
    (xs : List (Producer.R d L)) (m : ℕ)
    (hg : ∀ g ∈ gs, ScaleRun.SpanBound (g.term u))
    (hx : ∀ x ∈ xs, ScaleRun.SpanBound (x.term u)) :
    ∀ y ∈ Producer.layer u j gs xs m, ScaleRun.SpanBound (y.term u) := by
  induction m with
  | zero => exact hx
  | succ m ih =>
      intro y hy
      obtain ⟨g, hgm, h⟩ := List.mem_flatMap.mp hy
      obtain ⟨z, hzm, h⟩ := List.mem_flatMap.mp h
      split at h
      · rename_i join
        obtain rfl := List.mem_singleton.mp h
        exact ScaleRun.bracket_span _ _ join (hg g hgm) (ih z hzm)
      · contradiction

theorem layer_word_span (u : Disorder) (j : ℕ) (gs : List (Producer.G d L))
    (xs : List (Producer.R d L)) (m : ℕ) (hL : 0 < L)
    (hg : ∀ g ∈ gs, ScaleRun.SpanBound (g.term u))
    (hx : ∀ x ∈ xs, ScaleRun.SpanBound (x.term u)) :
    ∀ y ∈ Producer.layer u j gs xs m,
      (y.word u).data.supp.ival.len ≤ 3 * (y.word u).data.paid := by
  have hs_all : ∀ q y, y ∈ Producer.layer u j gs xs q → ScaleRun.SpanBound (y.term u) := by
    intro q
    induction q with
    | zero => exact hx
    | succ m ih =>
        intro y hy
        obtain ⟨g, hgm, h⟩ := List.mem_flatMap.mp hy
        obtain ⟨z, hzm, h⟩ := List.mem_flatMap.mp h
        split at h
        · rename_i join
          obtain rfl := List.mem_singleton.mp h
          exact ScaleRun.bracket_span _ _ join (hg g hgm) (ih z hzm)
        · contradiction
  have hs : ∀ y ∈ Producer.layer u j gs xs m, ScaleRun.SpanBound (y.term u) :=
    hs_all m
  induction m with
  | zero =>
      intro y hy
      exact occ_word_span y u hL (hx y hy)
  | succ m ih =>
      intro y hy
      obtain ⟨g, hgm, h⟩ := List.mem_flatMap.mp hy
      obtain ⟨z, hzm, h⟩ := List.mem_flatMap.mp h
      split at h
      · rename_i join
        obtain rfl := List.mem_singleton.mp h
        apply comm_word_span g z u j join (hg g hgm) (hs_all m z hzm) hL
      · contradiction

theorem prefix_output_span (mask : ℤ → Bool) (u : Disorder)
    (L N j : ℕ) (hL : 0 < L) :
    (∀ x ∈ (Producer.run d mask u L N j).regular,
      (x.word u).data.supp.ival.len ≤ 3 * (x.word u).data.paid) ∧
    (∀ x ∈ (Producer.run d mask u L N j).diagonal,
      (x.word u).data.supp.ival.len ≤ 3 * (x.word u).data.paid) := by
  obtain ⟨hd, hr⟩ := Producer.run_eval d mask u u L N j
  obtain ⟨gd, gr⟩ := Prefix.Inventory.run_geometry d.χ d.n N mask d.γ u d.o L j
  constructor
  · intro x hx
    apply occ_word_span_of_short x u hL
    have hm : x.term u ∈ (Prefix.run d.χ d.n N mask d.γ u d.o L j).regular := by
      rw [← hr]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    exact (gr _ hm).1
  · intro x hx
    apply occ_word_span_of_short x u hL
    have hm : x.term u ∈ (Prefix.run d.χ d.n N mask d.γ u d.o L j).diagonal := by
      rw [← hd]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    exact (gd _ hm).1

theorem prefix_output_term_span (mask : ℤ → Bool) (u : Disorder)
    (L N j : ℕ) :
    (∀ x ∈ (Producer.run d mask u L N j).regular,
      ScaleRun.SpanBound (x.term u)) ∧
    (∀ x ∈ (Producer.run d mask u L N j).diagonal,
      ScaleRun.SpanBound (x.term u) ) := by
  obtain ⟨hd, hr⟩ := Producer.run_eval d mask u u L N j
  obtain ⟨gd, gr⟩ := Prefix.Inventory.run_geometry d.χ d.n N mask d.γ u d.o L j
  constructor
  · intro x hx
    exact ScaleRun.prefix_span _ ((gr _ (by rw [← hr]; exact List.mem_map.mpr ⟨x,hx,rfl⟩)).1)
  · intro x hx
    exact ScaleRun.prefix_span _ ((gd _ (by rw [← hd]; exact List.mem_map.mpr ⟨x,hx,rfl⟩)).1)

/-! A deferred tree is span-safe by a plain induction on its constructors.  The
  predicate records the invariant on every series payload and every rotation
  generator; thus it also applies after any number of reopenings. -/

def Producer.Deferred.SpanSafe (u : Disorder) : Producer.Deferred d L → Prop
  | .zero => True
  | .series f _ => ∀ m x, x ∈ f m → ScaleRun.SpanBound (x.term u)
  | .add a b => a.SpanSafe u ∧ b.SpanSafe u
  | .rotate gs _ t =>
      (∀ g ∈ gs, ScaleRun.SpanBound (g.term u)) ∧ t.SpanSafe u

theorem Producer.Deferred.open_term_span (u : Disorder) (M : ℕ)
    (t : Producer.Deferred d L) (h : t.SpanSafe u) :
    ∀ x ∈ (t.openAt u M).1, ScaleRun.SpanBound (x.term u) := by
  induction t with
  | zero => simp [Producer.Deferred.openAt]
  | series f b =>
      intro x hx
      simp only [Producer.Deferred.openAt, List.mem_flatMap] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      exact h (i+b) x hxi
  | add a b ia ib =>
      intro x hx
      simp only [Producer.Deferred.openAt, List.mem_append] at hx
      exact hx.elim (ia h.1 x) (ib h.2 x)
  | rotate gs j t ih =>
      intro x hx
      simp only [Producer.Deferred.openAt, List.mem_flatMap] at hx
      obtain ⟨m, hm, hxm⟩ := hx
      have old : ∀ y ∈ (t.openAt u M).1, ScaleRun.SpanBound (y.term u) :=
        ih h.2
      have lay := layer_term_span u j gs (t.openAt u M).1 m
        (fun g hg => h.1 g hg) old
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hxm
      have hz' := lay z hz
      simpa [ScaleRun.SpanBound, Occ.weighted, Prefix.scale] using hz'

theorem Producer.Deferred.open_word_span (u : Disorder) (M : ℕ)
    (t : Producer.Deferred d L) (hL : 0 < L) (h : t.SpanSafe u) :
    ∀ x ∈ (t.openAt u M).1,
      (x.word u).data.supp.ival.len ≤ 3 * (x.word u).data.paid := by
  intro x hx
  exact occ_word_span x u hL (t.open_term_span u M h x hx)

theorem producer_deferred_safe (mask : ℤ → Bool) (u : Disorder) (L N j : ℕ) :
    (Producer.deferred d mask u L N j).SpanSafe u := by
  induction j with
  | zero => simp [Producer.deferred, Producer.Deferred.SpanSafe]
  | succ j ih =>
      let s := Producer.run d mask u L N j
      let i := Producer.inputs u (j+1) s
      have base := prefix_output_term_span (d := d) mask u L N j
      have reg : ∀ x ∈ s.regular, ScaleRun.SpanBound (x.term u) := base.1
      have diag : ∀ x ∈ s.diagonal, ScaleRun.SpanBound (x.term u) := base.2
      have split (off : Bool) (x : Producer.R d L) (hx : ScaleRun.SpanBound (x.term u)) :
          ScaleRun.SpanBound ((Occ.split x off (j+1)).term u) := by
        cases off <;>
          simpa [ScaleRun.SpanBound, Occ.split, Prefix.scale, Prefix.diagonalPart,
            Prefix.offPart] using hx
      have inv (x : Producer.R d L) (hx : ScaleRun.SpanBound (x.term u)) :
          ScaleRun.SpanBound ((Occ.inv x (j+1)).term u) := by
        simpa [ScaleRun.SpanBound, Occ.inv, Prefix.invert] using hx
      have ordinary : ∀ x ∈ i.diagonal ++ i.carry, ScaleRun.SpanBound (x.term u) := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · rcases List.mem_append.mp h with h | h
          · exact diag x h
          · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
            exact split false y (reg y (List.mem_filter.mp hy).1)
        · exact reg x (List.mem_filter.mp h).1
      have off : ∀ x ∈ i.off, ScaleRun.SpanBound (x.term u) := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        exact split true y (reg y (List.mem_filter.mp hy).1)
      have generators : ∀ x ∈ i.gs, ScaleRun.SpanBound (x.term u) := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
        exact inv (Occ.split z true (j+1))
          (off (Occ.split z true (j+1)) (List.mem_map.mpr ⟨z,hz,rfl⟩))
      have corr : ∀ m x, x ∈ Producer.correction u (j+1) i.gs i.off
          (i.diagonal ++ i.carry) m → ScaleRun.SpanBound (x.term u) := by
        intro m x hx
        rcases List.mem_append.mp hx with h | h
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
          exact layer_term_span u (j+1) i.gs i.off (m+1) generators off y hy
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
          exact layer_term_span u (j+1) i.gs (i.diagonal ++ i.carry) (m+1)
            generators ordinary y hy
      change (Producer.Deferred.add _ _).SpanSafe u
      exact ⟨⟨generators, ih⟩, corr⟩

end ImbrieModel.CrowdedRun
