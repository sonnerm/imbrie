import imbrie.I1VPhys
import imbrie.I1FRun
import imbrie.I1WPass
import imbrie.I1WPrim
import imbrie.I1VFrame

/-!
# I1VModel: producibility and pass-record helpers for the interface `I1FRun.Run`

* `Ext`, `Prod`: extensions of a run (same reference and `U`) and records producible from every extension;
  `prod_split`, `prod_word`, `prod_resid`, `prod_foldl`, `prod_smul_foldl`, `prod_list`;
  `Tmap_append_atom`, `atoms_append_map`, `cores_append_map`, `rot_skew`.
* Pass-record producibility: `ordNeed`, `pendNeedO`, `pendNeedP`, `prod_ord_after`, `prod_pend_after`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1VModel

open MBL ImbrieModel PX PX.PW I1WPass I1WPrim I1VFrame I1VPhys I1FRun

variable {L : ℕ}

/-! ## Extensions of an interface state: same reference and `U`, more records and generators -/

structure Ext (s s' : St L) : Prop where
  ref : s'.ref = s.ref
  recs : s.recs ⊆ s'.recs
  gens : s.gens ⊆ s'.gens
  U : s'.U = s.U

theorem Ext.rfl' (s : St L) : Ext s s := ⟨rfl, subset_rfl, subset_rfl, rfl⟩

theorem Ext.trans' {s1 s2 s3 : St L} (h1 : Ext s1 s2) (h2 : Ext s2 s3) : Ext s1 s3 :=
  ⟨h2.ref.trans h1.ref, h1.recs.trans h2.recs, h1.gens.trans h2.gens, h2.U.trans h1.U⟩

theorem Ext.atoms_eq {s s' : St L} (h : Ext s s') : atoms s' = atoms s := by
  unfold atoms; rw [h.ref]

theorem Ext.cores_eq {s s' : St L} (h : Ext s s') : cores s' = cores s := by
  unfold cores; rw [h.ref]

theorem Ext.D_eq {s s' : St L} (h : Ext s s') : I1FRun.D s' = I1FRun.D s := by
  unfold I1FRun.D; rw [h.atoms_eq, h.cores_eq]

theorem Ext.free_eq {s s' : St L} (h : Ext s s') : free s' = free s := by
  unfold free; rw [h.cores_eq]

theorem Ext.Tmap_eq (par : I1FRun.Params) {s s' : St L} (h : Ext s s') : Tmap par s' = Tmap par s := by
  funext W
  unfold Tmap; rw [h.cores_eq, h.free_eq]

/-! ## Producible records -/

/-- `A` can be made a record from every extension of `s` that is a run. -/
def Prod (par : I1FRun.Params) (s : St L) (A : Op L) : Prop :=
  ∀ s1, Run par s1 → Ext s s1 → ∃ s2, Run par s2 ∧ Ext s1 s2 ∧ A ∈ s2.recs

variable {par : I1FRun.Params}

theorem prod_of_mem {s : St L} {A : Op L} (h : A ∈ s.recs) : Prod par s A :=
  fun s1 h1 he => ⟨s1, h1, Ext.rfl' s1, he.recs h⟩

/-- Every skew-Hermitian operator is a generator of an extension (the interface's `shell`). -/
theorem gen_of_skew {s : St L} (h : Run par s) {A : Op L} (hA : star A = -A) :
    ∃ s', Run par s' ∧ Ext s s' ∧ A ∈ s'.gens := by
  have e : (1 / 2 : ℂ) • (A - star A) = A := by
    rw [hA, sub_neg_eq_add, ← two_smul ℂ A, smul_smul]
    norm_num
  refine ⟨{ s with gens := insert ((1 / 2 : ℂ) • (A - star A)) s.gens }, Run.shell h A,
    ⟨rfl, subset_rfl, Set.subset_insert _ _, rfl⟩, ?_⟩
  rw [e]
  exact Set.mem_insert _ _

theorem prod_split {s : St L} {W : Op L} (h : Prod par s W) :
    Prod par s (Tmap par s W) ∧ Prod par s (W - Tmap par s W) := by
  constructor
  · intro s1 h1 he
    obtain ⟨s2, h2, he2, hW⟩ := h s1 h1 he
    have hT : Tmap par s2 = Tmap par s := (he.trans' he2).Tmap_eq par
    have hext : Ext s2 { s2 with recs := insert (Tmap par s2 W) (insert (W - Tmap par s2 W) s2.recs) } :=
      ⟨rfl, fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx), subset_rfl, rfl⟩
    refine ⟨_, Run.split h2 hW, he2.trans' hext, ?_⟩
    show Tmap par s W ∈ insert (Tmap par s2 W) (insert (W - Tmap par s2 W) s2.recs)
    rw [hT]
    exact Set.mem_insert _ _
  · intro s1 h1 he
    obtain ⟨s2, h2, he2, hW⟩ := h s1 h1 he
    have hT : Tmap par s2 = Tmap par s := (he.trans' he2).Tmap_eq par
    have hext : Ext s2 { s2 with recs := insert (Tmap par s2 W) (insert (W - Tmap par s2 W) s2.recs) } :=
      ⟨rfl, fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx), subset_rfl, rfl⟩
    refine ⟨_, Run.split h2 hW, he2.trans' hext, ?_⟩
    show W - Tmap par s W ∈ insert (Tmap par s2 W) (insert (W - Tmap par s2 W) s2.recs)
    rw [hT]
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

theorem prod_word {s : St L} {F A : Op L} (hF : Prod par s F) (hA : star A = -A) (κ : ℝ) :
    Prod par s ((κ : ℂ) • (A * F - F * A)) := by
  intro s1 h1 he
  obtain ⟨s2, h2, he2, hF2⟩ := hF s1 h1 he
  obtain ⟨s3, h3, he3, hA3⟩ := gen_of_skew h2 hA
  have hext : Ext s3 { s3 with recs := insert ((κ : ℂ) • (A * F - F * A)) s3.recs } :=
    ⟨rfl, Set.subset_insert _ _, subset_rfl, rfl⟩
  refine ⟨_, Run.word h3 hA3 (he3.recs hF2) κ, he2.trans' (he3.trans' hext), ?_⟩
  exact Set.mem_insert _ _

theorem prod_resid {s : St L} {W A : Op L} (hW : Prod par s W) (hA : star A = -A) :
    Prod par s (W + (A * I1FRun.D s - I1FRun.D s * A)) := by
  intro s1 h1 he
  obtain ⟨s2, h2, he2, hW2⟩ := hW s1 h1 he
  obtain ⟨s3, h3, he3, hA3⟩ := gen_of_skew h2 hA
  have hD : I1FRun.D s3 = I1FRun.D s := ((he.trans' he2).trans' he3).D_eq
  have hext : Ext s3 { s3 with recs := insert (W + (A * I1FRun.D s3 - I1FRun.D s3 * A)) s3.recs } :=
    ⟨rfl, Set.subset_insert _ _, subset_rfl, rfl⟩
  refine ⟨_, Run.resid h3 (he3.recs hW2) hA3, he2.trans' (he3.trans' hext), ?_⟩
  show W + (A * I1FRun.D s - I1FRun.D s * A) ∈ insert (W + (A * I1FRun.D s3 - I1FRun.D s3 * A)) s3.recs
  rw [hD]
  exact Set.mem_insert _ _

/-- Several producible records at once. -/
theorem prod_list {s : St L} (l : List (Op L)) (h : ∀ A ∈ l, Prod par s A) :
    ∀ s1, Run par s1 → Ext s s1 → ∃ s2, Run par s2 ∧ Ext s1 s2 ∧ ∀ A ∈ l, A ∈ s2.recs := by
  induction l with
  | nil => exact fun s1 h1 _ => ⟨s1, h1, Ext.rfl' s1, fun A hA => absurd hA List.not_mem_nil⟩
  | cons A l ih =>
    intro s1 h1 he
    obtain ⟨s2, h2, he2, hA2⟩ := h A List.mem_cons_self s1 h1 he
    obtain ⟨s3, h3, he3, hl3⟩ := ih (fun B hB => h B (List.mem_cons_of_mem _ hB)) s2 h2 (he.trans' he2)
    refine ⟨s3, h3, he2.trans' he3, fun B hB => ?_⟩
    rcases List.mem_cons.1 hB with rfl | hB
    · exact he3.recs hA2
    · exact hl3 B hB

/-- A nest of commutators with skew generators. -/
theorem prod_foldl {s : St L} {α : Type*} (a : α → Op L) (ha : ∀ t, star (a t) = -(a t)) :
    ∀ (l : List α) (F : Op L), Prod par s F →
      Prod par s (l.foldl (fun Y t => PX.comm (a t) Y) F) := by
  intro l
  induction l with
  | nil => exact fun F hF => hF
  | cons t l ih =>
    intro F hF
    simp only [List.foldl_cons]
    refine ih _ ?_
    have h := prod_word hF (ha t) 1
    have e : ((1 : ℝ) : ℂ) • (a t * F - F * a t) = PX.comm (a t) F := by
      rw [Complex.ofReal_one, one_smul]
      rfl
    rw [e] at h
    exact h

/-- A nonempty nest with a real coefficient. -/
theorem prod_smul_foldl {s : St L} {α : Type*} (a : α → Op L) (ha : ∀ t, star (a t) = -(a t))
    (l : List α) (hl : l ≠ []) (F : Op L) (hF : Prod par s F) (c : ℝ) :
    Prod par s ((c : ℂ) • l.foldl (fun Y t => PX.comm (a t) Y) F) := by
  obtain ⟨l', t, rfl⟩ := List.eq_nil_or_concat l |>.resolve_left hl
  rw [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact prod_word (prod_foldl a ha l' F hF) (ha t) c

/-! ## Reference updates and the frame update -/

theorem Tmap_append_atom (par : I1FRun.Params) (s : St L) (a : I1FRun.Atom L) :
    Tmap par { s with ref := s.ref ++ [.atom a] } = Tmap par s := by
  funext W
  unfold Tmap free
  rw [cores_append_atom]

theorem filterMap_atom_atom (l : List (I1FRun.Atom L)) :
    List.filterMap (Item.atom? ∘ Item.atom) l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons]
    show (a :: List.filterMap (Item.atom? ∘ Item.atom) l) = a :: l
    rw [ih]

theorem atoms_append_map (s : St L) (l : List (I1FRun.Atom L)) :
    atoms { s with ref := s.ref ++ l.map Item.atom } = atoms s ++ l := by
  simp only [atoms, List.filterMap_append, List.filterMap_map]
  rw [filterMap_atom_atom]

theorem cores_append_map (s : St L) (l : List (I1FRun.Atom L)) :
    cores { s with ref := s.ref ++ l.map Item.atom } = cores s := by
  simp [cores, List.filterMap_append, List.filterMap_map, Item.core?]

/-- The frame update `U ← e^{A} U` with a skew `A` (the interface's `shell` then `rot`). -/
theorem rot_skew {s : St L} (h : Run par s) {A : Op L} (hA : star A = -A) :
    ∃ s', Run par s' ∧ s'.ref = s.ref ∧ s.recs ⊆ s'.recs ∧ s'.U = NormedSpace.exp A * s.U := by
  obtain ⟨s1, h1, he1, hA1⟩ := gen_of_skew h hA
  refine ⟨_, Run.rot h1 hA1, he1.ref, he1.recs, ?_⟩
  show NormedSpace.exp A * s1.U = _
  rw [he1.U]

/-! ## Every record of the completed pass is producible from a run with an exact reference -/

section PassStep
variable (P : PX.Params) (Y : GState L) (cs : Units L) (s : St L)

theorem phys_Ahat_skew (π : Prim Y.st) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    star (phys Y.st (Ahat P Y.st π i t)) = - phys Y.st (Ahat P Y.st π i t) :=
  phys_skew Y.st (I1WHerm.Ahat_skew P Y.st π i t)

theorem phys_Aghat_skew (π : Prim Y.st) (i : Y.st.ord.idx) :
    star (phys Y.st (Aghat P Y.st π i)) = - phys Y.st (Aghat P Y.st π i) :=
  phys_skew Y.st (I1WHerm.Aghat_skew P Y.st π i)

variable {P Y cs s}

theorem prod_gd (hS : ∀ W, Tmap par s (phys Y.st W) = phys Y.st (smear cs W)) (i : Y.st.ord.idx)
    (hi : Prod par s (phys Y.st (Y.st.ord.entry i).op)) :
    Prod par s (phys Y.st ((compPrim P cs Y.st).gd i)) := by
  show Prod par s (phys Y.st (smear cs (Y.st.ord.entry i).op))
  rw [← hS]
  exact (prod_split hi).1

theorem prod_goff (hS : ∀ W, Tmap par s (phys Y.st W) = phys Y.st (smear cs W)) (i : Y.st.ord.idx)
    (hi : Prod par s (phys Y.st (Y.st.ord.entry i).op)) :
    Prod par s (phys Y.st (I1WPass.goff Y.st (compPrim P cs Y.st) i)) := by
  rw [phys_goff]
  show Prod par s (phys Y.st (Y.st.ord.entry i).op - phys Y.st (smear cs (Y.st.ord.entry i).op))
  rw [← hS]
  exact (prod_split hi).2

theorem prod_R (hD : I1FRun.D s = phys Y.st Y.st.D)
    (hS : ∀ W, Tmap par s (phys Y.st W) = phys Y.st (smear cs W)) (i : Y.st.ord.idx)
    (hi : Prod par s (phys Y.st (Y.st.ord.entry i).op)) :
    Prod par s (phys Y.st (I1WPass.R P Y.st (compPrim P cs Y.st) i)) := by
  rw [phys_R]
  split_ifs
  · exact hi
  · have h := prod_resid (prod_goff (P := P) hS i hi) (phys_Aghat_skew P Y (compPrim P cs Y.st) i)
    rw [hD] at h
    exact h

theorem prod_sOp (hD : I1FRun.D s = phys Y.st Y.st.D)
    (hS : ∀ W, Tmap par s (phys Y.st W) = phys Y.st (smear cs W)) (sd : I1WPass.Seed P Y.st (compPrim P cs Y.st))
    (hi : Prod par s (phys Y.st (Y.st.ord.entry sd.1.1).op)) :
    Prod par s (phys Y.st (I1WPass.sOp P Y.st (compPrim P cs Y.st) sd)) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := sd
  cases κ
  · exact hi
  · exact prod_gd hS i hi
  · exact prod_goff hS i hi
  · exact prod_R hD hS i hi
  · exact hi

theorem ofFn_ne_nil {α : Type*} {m : ℕ} (hm : 1 ≤ m) (f : Fin m → α) : List.ofFn f ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this
  omega

theorem prod_nest_smul {m : ℕ} (hm : 1 ≤ m) (w : Fin m → AccIx P Y.st (compPrim P cs Y.st))
    (F₀ : Op L) (hF : Prod par s (phys Y.st F₀)) (c : ℝ) :
    Prod par s (phys Y.st (((c : ℝ) : ℂ) • nest P Y.st (compPrim P cs Y.st) F₀ w)) := by
  rw [phys_smul, phys_nest]
  exact prod_smul_foldl (fun t : AccIx P Y.st (compPrim P cs Y.st) => phys Y.st (Ahat P Y.st _ t.1.1 t.1.2))
    (fun t => phys_Ahat_skew P Y _ t.1.1 t.1.2) _ (ofFn_ne_nil hm w) _ hF c

theorem prod_wOp (hD : I1FRun.D s = phys Y.st Y.st.D)
    (hS : ∀ W, Tmap par s (phys Y.st W) = phys Y.st (smear cs W)) (w : I1WPass.Word P Y.st (compPrim P cs Y.st))
    (hi : Prod par s (phys Y.st (Y.st.ord.entry w.2.1.1.1.1).op)) :
    Prod par s (phys Y.st (I1WPass.wOp P Y.st (compPrim P cs Y.st) w)) :=
  prod_nest_smul w.2.2.1 w.2.1.2 _ (prod_sOp hD hS w.2.1.1 hi) _

theorem prod_qOp (w : I1WPass.QWord P Y.st (compPrim P cs Y.st))
    (hq : Prod par s (phys Y.st (Y.st.pend.entry w.2.1.1).op)) :
    Prod par s (phys Y.st (I1WPass.qOp P Y.st (compPrim P cs Y.st) w)) :=
  prod_nest_smul w.2.2.1 w.2.1.2 _ hq _

theorem prod_zOp (hD : I1FRun.D s = phys Y.st Y.st.D)
    (hS : ∀ W, Tmap par s (phys Y.st W) = phys Y.st (smear cs W)) (z : I1WPass.ZWord P Y.st (compPrim P cs Y.st))
    (hi : Prod par s (phys Y.st (Y.st.ord.entry z.2.1.1.1).op)) :
    Prod par s (phys Y.st (I1WPass.zOp P Y.st (compPrim P cs Y.st) z)) :=
  prod_nest_smul z.2.2.1 z.2.1.2 _ (prod_R hD hS _ hi) _

end PassStep

/-! ## The pass step -/

section Need
variable (P : PX.Params) (X : PX.State L) (π : Prim X)

/-- The old record a record of the pass after it is made from (its seed). -/
def ordNeed : (wstateZ P X π).ord.idx → X.ord.idx
  | .inl i => i.1
  | .inr w => w.1.2.1.1.1.1

/-- The old records a pending record after the pass is made from. -/
def pendNeedO : (wstateZ P X π).pend.idx → Finset X.ord.idx
  | .inl (.inl _) => ∅
  | .inl (.inr (.inl i)) => {i.1}
  | .inl (.inr (.inr (.inl w))) => {w.1.2.1.1.1.1}
  | .inl (.inr (.inr (.inr _))) => ∅
  | .inr z => {z.2.1.1.1}

/-- The old pending records a pending record after the pass is made from. -/
def pendNeedP : (wstateZ P X π).pend.idx → Finset X.pend.idx
  | .inl (.inl q) => {q}
  | .inl (.inr (.inl _)) => ∅
  | .inl (.inr (.inr (.inl _))) => ∅
  | .inl (.inr (.inr (.inr w))) => {w.2.1.1}
  | .inr _ => ∅

end Need

section Targets
variable {P : PX.Params} {Y : GState L} {cs : Units L} {s : St L}

theorem prod_ord_after (hD : I1FRun.D s = phys Y.st Y.st.D)
    (hS : ∀ W, Tmap par s (phys Y.st W) = phys Y.st (smear cs W)) {I0 : Finset Y.st.ord.idx}
    (hI0 : ∀ i ∈ I0, phys Y.st (Y.st.ord.entry i).op ∈ s.recs)
    (i' : (wstateZ P Y.st (compPrim P cs Y.st)).ord.idx)
    (h : ordNeed P Y.st (compPrim P cs Y.st) i' ∈ I0) :
    Prod par s (phys Y.st ((wstateZ P Y.st (compPrim P cs Y.st)).ord.entry i').op) := by
  rcases i' with i | w
  · exact prod_of_mem (hI0 _ h)
  · exact prod_wOp hD hS w.1 (prod_of_mem (hI0 _ h))

theorem prod_pend_after (hD : I1FRun.D s = phys Y.st Y.st.D)
    (hS : ∀ W, Tmap par s (phys Y.st W) = phys Y.st (smear cs W)) {I0 : Finset Y.st.ord.idx}
    (hI0 : ∀ i ∈ I0, phys Y.st (Y.st.ord.entry i).op ∈ s.recs) {Q0 : Finset Y.st.pend.idx}
    (hQ0 : ∀ q ∈ Q0, phys Y.st (Y.st.pend.entry q).op ∈ s.recs)
    (q' : (wstateZ P Y.st (compPrim P cs Y.st)).pend.idx)
    (h1 : pendNeedO P Y.st (compPrim P cs Y.st) q' ⊆ I0)
    (h2 : pendNeedP P Y.st (compPrim P cs Y.st) q' ⊆ Q0) :
    Prod par s (phys Y.st ((wstateZ P Y.st (compPrim P cs Y.st)).pend.entry q').op) := by
  rcases q' with (q | (i | w | w)) | z
  · exact prod_of_mem (hQ0 q (h2 (Finset.mem_singleton_self q)))
  · exact prod_R hD hS i.1 (prod_of_mem (hI0 _ (h1 (Finset.mem_singleton_self _))))
  · exact prod_wOp hD hS w.1 (prod_of_mem (hI0 _ (h1 (Finset.mem_singleton_self _))))
  · exact prod_qOp w (prod_of_mem (hQ0 _ (h2 (Finset.mem_singleton_self _))))
  · exact prod_zOp hD hS z (prod_of_mem (hI0 _ (h1 (Finset.mem_singleton_self _))))

end Targets

end I1VModel
