import imbrie.QPMR

/-!
# QPMRPrin · MEASRUN row PRIN

`QPMR.PrinStmt`: the principal clause with the bound on the near-energy difference is measurable.
The principal predicate reads only the roster (selection, grade, box, booking), so along the
renamings `Y₀ ≅ (w x).Y` it is a constant of the reference; the near energy is a finite sum of
diagonal entries of atoms of the reference, measurable by the presentation.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MeasureTheory MBL ImbrieModel PX PX.PW PX.RP

namespace QPMRPrin

variable {L : ℕ}

/-- The booking fields of a renamed roster (the type of a booking depends on the partition). -/
theorem reindex_book {R R' : I1ZDefs.Roster L} (ea : R.aIdx ≃ R'.aIdx)
    (eo : R.oIdx ≃ R'.oIdx) (ep : R.pIdx ≃ R'.pIdx) (eg : R.gIdx ≃ R'.gIdx)
    (h : I1QRel.reindex R ea eo ep eg = R') (i : R.oIdx) :
    HEq (R'.ometa (eo i)).2.2.2 (R.ometa i).2.2.2 ∧ ∀ j, HEq (R'.abook (ea j)) (R.abook j) := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos', Nres',
    G', gmeta', orig'⟩
  dsimp only at ea eo ep eg i ⊢
  simp only [I1QRel.reindex, I1ZDefs.Roster.mk.injEq] at h
  obtain ⟨rfl, rfl, -, rfl, -, -, h7, -, h9, -⟩ := h
  simp only [heq_eq_eq] at h7 h9
  constructor
  · apply heq_of_eq; rw [← h9]; simp
  · intro j; apply heq_of_eq; rw [← h7]; simp

theorem ord_book {Y Y' : GState L} (e : I1QRel.RIso Y Y') (i : Y.st.ord.idx) :
    HEq (Y'.st.ord.entry (e.eo i)).book (Y.st.ord.entry i).book :=
  (reindex_book (R := I1ZDefs.rosterView Y) (R' := I1ZDefs.rosterView Y') e.ea e.eo e.ep e.eg
    e.view i).1

theorem atom_book {Y Y' : GState L} (e : I1QRel.RIso Y Y') (i : Y.st.ord.idx)
    (j : Y.st.aIdx) : HEq (Y'.st.atom (e.ea j)).book (Y.st.atom j).book :=
  (reindex_book (R := I1ZDefs.rosterView Y) (R' := I1ZDefs.rosterView Y') e.ea e.eo e.ep e.eg
    e.view i).2 j

theorem phys_heq {p p' : Partition L} (h : p = p') {b : Finset (Fin p.n)}
    {b' : Finset (Fin p'.n)} (hb : HEq b b') : p.phys b = p'.phys b' := by
  subst h; rw [eq_of_heq hb]

theorem inter_heq {n n' : ℕ} (h : n = n') {a b : Finset (Fin n)} {a' b' : Finset (Fin n')}
    (ha : HEq a a') (hb : HEq b b') : (a ∩ b).Nonempty ↔ (a' ∩ b').Nonempty := by
  subst h; cases ha; cases hb; rfl

theorem phys_book {Y Y' : GState L} (r : I1QRel.RIso Y Y') (i : Y.st.ord.idx) :
    Y'.st.part.phys (Y'.st.ord.entry (r.eo i)).book = Y.st.part.phys (Y.st.ord.entry i).book :=
  phys_heq r.part_eq (ord_book r i)

/-- The principal predicate is carried by a renaming. -/
theorem isPrin_iff (F : QPRun.RuleFam) (γ : ℝ) (ω ω' : Disorder) (e : CD.Key) (n : ℕ)
    {Y Y' : GState L} (r : I1QRel.RIso Y Y') (Fr : PP.Reg) (B : Finset ℤ) (i : Y.st.ord.idx) :
    QPRLK.IsPrin'' F γ ω' e n Y'.st Fr B (r.eo i) ↔ QPRLK.IsPrin'' F γ ω e n Y.st Fr B i := by
  have hk := r.k_eq
  have hp := phys_book r i
  have hg := (r.ord_meta i).1
  have hbox : boxG F.bp (F.Pr γ ω') 0 Fr Y'.st (r.eo i) = boxG F.bp (F.Pr γ ω) 0 Fr Y.st i := by
    unfold boxG ctxG RP.reach
    rw [hk, hp]; rfl
  have hs : Weak.selSet (F.Pr γ ω') Y'.st = r.eo '' Weak.selSet (F.Pr γ ω) Y.st := by
    ext i'
    obtain ⟨j, rfl⟩ := r.eo.surjective i'
    rw [Set.mem_image]
    have : r.eo j ∈ Weak.selSet (F.Pr γ ω') Y'.st ↔ j ∈ Weak.selSet (F.Pr γ ω) Y.st := by
      simp only [Weak.selSet, Set.mem_ofPred_eq, hk, (r.ord_meta j).1]; rfl
    rw [this]
    constructor
    · intro h; exact ⟨j, h, rfl⟩
    · rintro ⟨j', hj', hjj⟩; rw [← r.eo.injective hjj]; exact hj'
  have hm : r.eo i ∈ Weak.selSet (F.Pr γ ω') Y'.st ↔ i ∈ Weak.selSet (F.Pr γ ω) Y.st := by
    simp only [Weak.selSet, Set.mem_ofPred_eq, hk, hg]; rfl
  have hsel : r.eo i ∈ Weak.sel (F.Pr γ ω') Y'.st ↔ i ∈ Weak.sel (F.Pr γ ω) Y.st := by
    rw [I1QNat.mem_sel_iff', I1QNat.mem_sel_iff', hm, hs, Set.finite_image_iff r.eo.injective.injOn]
  unfold QPRLK.IsPrin'' QPRLT1.IsPrin QPRLK.bookZ
  rw [hsel, hbox, hg, hp]

/-- The near energy through the renaming: a sum over the near atoms of the reference. -/
theorem enear_eq {Y Y' : GState L} (r : I1QRel.RIso Y Y') (i : Y.st.ord.idx) (u : Config L) :
    PN.enear Y'.st (r.eo i) u = ∑ j ∈ PN.near Y.st i, ((Y'.st.atom (r.ea j)).op u u).re := by
  unfold PN.enear
  refine (Finset.sum_equiv r.ea ?_ fun j _ => rfl).symm
  intro j
  simp only [PN.near, Finset.mem_filter, Finset.mem_univ, true_and]
  exact inter_heq (congrArg Partition.n r.part_eq).symm (atom_book r i j).symm
    (ord_book r i).symm

/-- **PRIN.** -/
theorem prin (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) :
    QPMR.PrinStmt F γ L e n := by
  intro T w hT hW B uQ vQ t
  set p := hW.pres with hp
  have := p.cO
  let E : p.Y₀.st.ord.idx → T → ℝ := fun i₀ x =>
    ∑ j ∈ PN.near p.Y₀.st i₀, (((w x).Y.st.atom ((p.e x).ea j)).op (QPRLT1.labL uQ) (QPRLT1.labL uQ)).re -
    ∑ j ∈ PN.near p.Y₀.st i₀, (((w x).Y.st.atom ((p.e x).ea j)).op (QPRLT1.labL vQ) (QPRLT1.labL vQ)).re
  have hE : ∀ i₀, Measurable (E i₀) := by
    intro i₀
    refine Measurable.sub ?_ ?_
    · exact Finset.measurable_sum _ fun j _ => Complex.measurable_re.comp (p.atom j _ _)
    · exact Finset.measurable_sum _ fun j _ => Complex.measurable_re.comp (p.atom j _ _)
  let ω₀ : Disorder := QPRLT1.ofBox e (fun _ => 0)
  let C : p.Y₀.st.ord.idx → Prop := fun i₀ =>
    QPRLK.IsPrin'' F γ ω₀ e n p.Y₀.st hW.F₀ B i₀
  have key : {x : T | ∃ i, QPRLK.IsPrin'' F γ (QPRLT1.ofBox e x) e n (w x).Y.st (w x).F B i ∧
      |PN.enear (w x).Y.st i (QPRLT1.labL uQ) - PN.enear (w x).Y.st i (QPRLT1.labL vQ)| ≤ t} =
      ⋃ i₀, {x : T | C i₀ ∧ |E i₀ x| ≤ t} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, hb⟩
      obtain ⟨i₀, rfl⟩ := (p.e x).eo.surjective i
      rw [hW.hF x] at hi
      refine ⟨i₀, (isPrin_iff F γ ω₀ (QPRLT1.ofBox e x) e n (p.e x) hW.F₀ B i₀).1 hi, ?_⟩
      rw [enear_eq, enear_eq] at hb
      exact hb
    · rintro ⟨i₀, hi, hb⟩
      refine ⟨(p.e x).eo i₀, ?_, ?_⟩
      · rw [hW.hF x]
        exact (isPrin_iff F γ ω₀ (QPRLT1.ofBox e x) e n (p.e x) hW.F₀ B i₀).2 hi
      · rw [enear_eq, enear_eq]
        exact hb
  rw [key]
  refine MeasurableSet.iUnion fun i₀ => ?_
  by_cases h : C i₀
  · have : {x : T | C i₀ ∧ |E i₀ x| ≤ t} = {x | |E i₀ x| ≤ t} := by
      ext x; simp [h]
    rw [this]
    exact measurableSet_le (hE i₀).abs measurable_const
  · have : {x : T | C i₀ ∧ |E i₀ x| ≤ t} = ∅ := by
      ext x; simp [h]
    rw [this]; exact MeasurableSet.empty

end QPMRPrin
