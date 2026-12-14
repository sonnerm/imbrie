import imbrie.QATestsCrowd
import imbrie.QATestsDelayed
import imbrie.QATestsGuard

/-! # Retention of ordinary records with a freely chosen larger grade

A witness record can absorb all savings from the crowded rule in its
seed, provided a witness for that seed is available at each higher
grade. This exact-grade property is preserved by unselected steps,
by strong rebookings and by words whose added connector cells are
already inside the corresponding witness principal.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QATests

open ImbrieModel PX PX.PW

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j s t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- Rebooking through a refinement leaves the same coarse cells. -/
theorem rebook_trans (X : Partition L) {Y Z : Partition L} (hr : Y.Refines Z)
    (B : Finset (Fin X.n)) : Y.rebook Z (X.rebook Y B) = X.rebook Z B := by
  ext c
  constructor
  · intro hc
    obtain ⟨-,x,hx⟩ := Finset.mem_filter.mp hc
    obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
    obtain ⟨-,y,hy⟩ := Finset.mem_filter.mp (Y.mem_phys.mp hx')
    obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
    have hcell := (refines_cell_eq hr (Y.cellOf_eq hy)).trans (Z.cellOf_eq hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, Finset.mem_inter.mpr
      ⟨by rw [← hcell]; exact Z.mem_cellOf y, hy'⟩⟩
  · intro hc
    obtain ⟨-,x,hx⟩ := Finset.mem_filter.mp hc
    obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Finset.mem_inter.mpr
      ⟨hx, X.phys_subset_rebook Y B hx'⟩⟩

/-- Every finite union in a retained booking commutes with rebooking. -/
theorem rebook_word {ι : Type} (X Y : Partition L) (B : Finset (Fin X.n))
    (D : Finset ι) (U : ι → Finset (Fin X.n)) :
    X.rebook Y (B ∪ D.biUnion U) = X.rebook Y B ∪ D.biUnion (fun i => X.rebook Y (U i)) := by
  ext c
  constructor
  · intro hc
    obtain ⟨-,x,hx⟩ := Finset.mem_filter.mp hc
    obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp (X.mem_phys.mp hx') with hb | hd
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, x, Finset.mem_inter.mpr ⟨hx, X.mem_phys.mpr hb⟩⟩)
    · obtain ⟨i,hi,hu⟩ := Finset.mem_biUnion.mp hd
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, x, Finset.mem_inter.mpr ⟨hx, X.mem_phys.mpr hu⟩⟩⟩)
  · intro hc
    rcases Finset.mem_union.mp hc with hb | hd
    · exact X.rebook_mono Y Finset.subset_union_left hb
    · obtain ⟨i,hi,hu⟩ := Finset.mem_biUnion.mp hd
      exact X.rebook_mono Y (fun z hz => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i,hi,hz⟩)) hu

/-- Physical contact survives rebooking. -/
theorem rebook_meet (X Y : Partition L) {B U : Finset (Fin X.n)} (h : (B ∩ U).Nonempty) :
    (X.rebook Y B ∩ X.rebook Y U).Nonempty := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨x,hx⟩ := X.cell_nonempty c
  obtain ⟨hb,hu⟩ := Finset.mem_inter.mp hc
  exact ⟨Y.cellOf x, Finset.mem_inter.mpr
    ⟨Y.mem_phys.mp (X.phys_subset_rebook Y B (X.cell_subset_phys hb hx)),
    Y.mem_phys.mp (X.phys_subset_rebook Y U (X.cell_subset_phys hu hx))⟩⟩

/-- Every grade at or above p is realized by an ordinary record on
exactly the rebooked cells. -/
def Lifted (X : Partition L) (Y : State L) (p : ℕ) (B : Finset (Fin X.n)) : Prop :=
  ∀ d, p ≤ d → ∃ i : Y.ord.idx, (Y.ord.entry i).grade = d ∧ (Y.ord.entry i).book = X.rebook Y.part B

def LiftedOrd (X Y : State L) (i : X.ord.idx) : Prop :=
  Lifted X.part Y (X.ord.entry i).grade (X.ord.entry i).book

/-- Same schedule, clocks and degree, fewer booked cells. The reset
can only decrease. -/
theorem reset_of_rebook {P Q : PX.Params} {X Y : State L}
    (hp : Schedule P) (hq : Schedule Q) (hQ : Q.Valid)
    (hclock : Y.k = X.k) (hr : X.part.Refines Y.part)
    {i : X.ord.idx} {k : Y.ord.idx} (hgr : (Y.ord.entry k).grade = (X.ord.entry i).grade)
    (hb : (Y.ord.entry k).book = X.part.rebook Y.part (X.ord.entry i).book)
    (hi : P.a X.k ≤ (X.ord.entry i).grade) :
    Weak.reset Q Y k ≤ Weak.reset P X i := by
  have hcard : (Y.ord.entry k).book.card ≤ (X.ord.entry i).book.card := by
    rw [hb]
    exact X.part.card_rebook_le hr _
  have hs : Q.s = P.s := hq.1.trans hp.1.symm
  have hk : Q.kc = P.kc := hq.2.1.trans hp.2.1.symm
  have ha : Q.a = P.a := hq.2.2.1.trans hp.2.2.1.symm
  have hβ : Q.β = P.β := hq.2.2.2.trans hp.2.2.2.symm
  by_cases hc : Weak.Crowded P X i
  · have hc' : Weak.Crowded Q Y k := by
      unfold Weak.Crowded
      rw [hclock,hk,hs,hβ,hgr]
      exact ⟨hc.1, hcard.trans hc.2⟩
    rw [Weak.reset_of_crowded Q Y hc', Weak.reset_of_crowded P X hc, hs, hclock,
      PX.Params.ashell, PX.Params.ashell, hk, ha, hβ]
    exact max_le_max (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hcard _) _)) le_rfl
  · rw [Weak.reset_of_not_crowded P X hc, ← hgr]
    exact Weak.reset_le_grade Q Y hQ (by rw [hclock,ha,hgr]; exact hi)


/-- The witness word on given accepted generators has an exact grade
and an exact union booking. -/
theorem ord_exact_shells {m : ℕ} {P : PX.Params} (X : State L) (π : I1WPass.Prim X)
    (k : X.ord.idx) (hk : k ∈ Weak.sel P X → k ∈ FC.short P X π (I1JPass.IsLongF P X))
    (i : Fin m → X.ord.idx) (hi : ∀ j, i j ∈ FC.short P X π (I1JPass.IsLongF P X)) (hm : 1 ≤ m)
    (b : Fin m → ShellIx X.aIdx) (hb : ∀ j, b j ∈ Weak.acc P X (i j))
    (hover : ∀ j, (Weak.tBook X (i j) (b j) ∩ ((X.ord.entry k).book ∪
      (Finset.univ.filter fun d => d < j).biUnion fun d => Weak.tBook X (i d) (b d))).Nonempty) :
    ∃ w : (FC.ordW' P X π (I1JPass.IsLongF P X)).idx,
      ((FC.ordW' P X π (I1JPass.IsLongF P X)).entry w).grade =
        (X.ord.entry k).grade + ∑ j, Weak.tGrade P X (i j) (b j) ∧
      ((FC.ordW' P X π (I1JPass.IsLongF P X)).entry w).book =
        (X.ord.entry k).book ∪ Finset.univ.biUnion fun j => Weak.tBook X (i j) (b j) := by
  let lng := I1JPass.IsLongF P X
  let a : Fin m → FC.AccIx P X π lng := fun j => ⟨(i j, b j), Finset.mem_biUnion.mpr
    ⟨i j, hi j, Finset.mem_image.mpr ⟨b j, hb j, rfl⟩⟩⟩
  have ht (j : Fin m) : Weak.tBook X (a j).1.1 (a j).1.2 = Weak.tBook X (i j) (b j) := by
    rfl
  have hs : ∃ s : FC.Seed P X π lng, OrdKind s.1.2 = true ∧ s.1.1 = k ∧
      FC.sBook P X π lng s = (X.ord.entry k).book := by
    by_cases h : k ∈ Weak.sel P X
    · exact ⟨⟨(k, .diag), hk h⟩, rfl, rfl, rfl⟩
    · exact ⟨⟨(k, .unsel), h⟩, rfl, rfl, rfl⟩
  obtain ⟨s, hs, hsk, hsb⟩ := hs
  have hret : FC.Retained P X π lng s a := by
    intro j
    simp only [ht, hsb]
    exact hover j
  let w : FC.Word P X π lng := ⟨m, ⟨(s, a), hm, hret⟩⟩
  refine ⟨Sum.inr ⟨w, hs⟩, ?_, ?_⟩
  · change FC.wGrade P X π lng w = _
    simp only [FC.wGrade, w, hsk, a]
  · change FC.wBook P X π lng w = _
    simp only [FC.wBook, w, hsb, ht]

/-- A copied record above the selection ceiling is unselected in the
witness at every higher grade as well. -/
theorem lifted_unselected {X : Partition L} {Z : GState L}
    {p : ℕ} {B : Finset (Fin X.n)} (P : PX.Params) (π : I1WPass.Prim Z.st) (lng : Z.st.ord.idx → Prop)
    (h : Lifted X Z.st p B) (hp : P.b Z.st.k ≤ p) :
    Lifted X (FC.cpassC P Z π lng).st p B := by
  intro d hd
  obtain ⟨i,hi,hb⟩ := h d hd
  have hu : i ∉ Weak.sel P Z.st := by
    intro hs
    exact not_lt_of_ge (hp.trans (hd.trans_eq hi.symm)) (WeakA.mem_selSet_of_mem_sel P hs).2
  exact ⟨Sum.inl ⟨i,hu⟩,hi,hb⟩

/-- Rebook both the local and witness ledgers, retaining all higher
grades on the same coarse cells. -/
theorem lifted_rebook {X X' : Partition L} {Z : GState L}
    {p : ℕ} {B : Finset (Fin X.n)} (g : GData Z)
    (h : Lifted X Z.st p B) (hr : X'.Refines g.part) (hs : Z.st.part.Refines g.part) :
    Lifted X' g.out.st p (X.rebook X' B) := by
  intro d hd
  obtain ⟨i,hg,hb⟩ := h d hd
  refine ⟨Sum.inl i,hg,?_⟩
  change Z.st.part.rebook g.part (Z.st.ord.entry i).book = X'.rebook g.part (X.rebook X' B)
  rw [hb, rebook_trans X hr, rebook_trans X hs]

/-- A lifted positive ordinary record at selection time promotes
immediately and persists through every subsequent clock. -/
theorem carried_lifted (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (hst : s ≤ t)
    {X : Partition L} {B : Finset (Fin X.n)} {p : ℕ}
    (h : Lifted X (QPT1Def.runT F par' γ L ω μ H s).Y.st p B)
    (hl : (F.P γ).a (s+1) ≤ p) (hu : p < (F.P γ).a (s+2)) :
    Carried (QRCLS.Wp F par' γ L ω μ H t) (QPT1Def.runT F par' γ L ω μ H t).F (X.phys B) := by
  obtain ⟨i,hg,hb⟩ := h p le_rfl
  have hi : i ∈ Weak.sel (F.Pr γ ω) (QPT1Def.runT F par' γ L ω μ H s).Y.st := by
    have hG := QULj.gf_runT F par' γ hL.valid L ω μ H
      (I1Hist.Ordered.sorted (GF.adm_of_admC hw.2.1).2) s
    rw [WeakA.mem_sel_iff _ hG, Weak.selSet, Set.mem_ofPred_eq, (QRCLS.runT_kF hw s).1, hg]
    exact ⟨hl,hu⟩
  let a : (QRCLS.Wp F par' γ L ω μ H s).st.aIdx := Sum.inr ⟨i, QUSw.mem_short_rowWit hL hw s hi⟩
  refine carried_of_witness_atom hw hst (a := a) ?_ ?_
  · rintro ⟨K,ρ,he⟩
    cases he
  · change _ ⊆ (QPT1Def.runT F par' γ L ω μ H s).Y.st.part.phys
      ((QPT1Def.runT F par' γ L ω μ H s).Y.st.ord.entry i).book
    rw [hb]
    exact X.phys_subset_rebook _ _

end QATests
