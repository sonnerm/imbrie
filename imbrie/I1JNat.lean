import imbrie.I1JPass
import imbrie.I1QNat
import imbrie.I1QOver

/-! # I1JNat · the refusal-dependent part of the pass `cpass` is natural under renaming (stage J-2)

Round `i1c`, worker Z4. Log `I1J_log.md` §J-2.

`I1QNat` proves that every sample-free test of the weak pass is carried by a renaming of states
(`I1QOver.RIsoO`) and parameters with the same roster numbers (`I1QNat.SameMeta`); the tests that
depend on refusal (`short`, `long`, `Rweight`, the accepted shells) are carried there **given** that
the admission answers agree (`I1QNat.AdmAgree`), because `Weak.IsLong` reads `‖A_t‖`.

Here the same is done for the pass `I1JPass.cpass P Y lng` with an arbitrary refusal predicate:
everything is carried given that the refusal predicates agree on the selected records along the
renaming (`LngAgree`). Then, for (f3):

* **`admittedF_iff`, `isLongF_iff`**: the length half of W7ᶜ and the (f3) refusal predicate are
  carried by every renaming (no hypothesis on answers): `IsLongF` reads the record's grade and
  booking, the clock, the frame's ends, the atoms' bookings and positivity, shell grades and
  bookings (`I1QNat.isLongPhys_iff`, `crowded_iff`, `shells_iff`, `accepted_iff`);
* **`lngAgree_F`**: hence `LngAgree` holds for `IsLongF` along every renaming of `GState`s. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1JNat

open PX I1QOver I1QNat I1JPass

variable {L : ℕ}

/-- **The refusal answers agree along a renaming of the ordinary records**, on the selected ones. -/
def LngAgree (P : Params) {X X' : State L} (eo : X.ord.idx ≃ X'.ord.idx) (lng : X.ord.idx → Prop)
    (lng' : X'.ord.idx → Prop) : Prop :=
  ∀ i ∈ Weak.sel P X, (lng' (eo i) ↔ lng i)

/-! ## Refusal and the accepted shells -/

section Refusal
variable {Pt : Partition L} {P P' : Params} {W W' : GOver L Pt}
  {lng : W.gs.st.ord.idx → Prop} {lng' : W'.gs.st.ord.idx → Prop}

theorem short_iff (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')
    (i : W.gs.st.ord.idx) : e.eo i ∈ short P' W'.gs.st lng' ↔ i ∈ short P W.gs.st lng := by
  unfold short
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (sel_iff e hm i).1 h1
    exact ⟨h1', fun h => h2 ((hL i h1').2 h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(sel_iff e hm i).2 h1, fun h => h2 ((hL i h1).1 h)⟩

theorem long_iff (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')
    (i : W.gs.st.ord.idx) : e.eo i ∈ long P' W'.gs.st lng' ↔ i ∈ long P W.gs.st lng := by
  unfold long
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (sel_iff e hm i).1 h1
    exact ⟨h1', (hL i h1').1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(sel_iff e hm i).2 h1, (hL i h1).2 h2⟩

/-- **The residual weight is carried** on selected records. -/
theorem Rweight_eq (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')
    (i : W.gs.st.ord.idx) (hi : i ∈ Weak.sel P W.gs.st) :
    Rweight P' W'.gs.st lng' (e.eo i) = Rweight P W.gs.st lng i := by
  have hl := hL i hi
  unfold Rweight
  by_cases h : lng i
  · have h' : lng' (e.eo i) := hl.2 h
    simp only [h, h', ↓reduceIte, owt' e]
  · have h' : ¬ lng' (e.eo i) := fun h'' => h (hl.1 h'')
    simp only [h, h', ↓reduceIte, hm.Cres, ogr' e, owt' e]

end Refusal

theorem mem_accSet (P : Params) (X : State L) (lng : X.ord.idx → Prop)
    (x : X.ord.idx × ShellIx X.aIdx) :
    x ∈ accSet P X lng ↔ x.1 ∈ short P X lng ∧ x.2 ∈ Weak.acc P X x.1 := by
  unfold accSet
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, t, ht, rfl⟩
    exact ⟨hi, ht⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x.1, h1, x.2, h2, rfl⟩

theorem acc_short (P : Params) (X : State L) (lng : X.ord.idx → Prop) (x : AccIx P X lng) :
    x.1.1 ∈ short P X lng :=
  ((mem_accSet P X lng x.1).1 x.2).1

theorem mem_short_sel (P : Params) (X : State L) (lng : X.ord.idx → Prop) {i : X.ord.idx}
    (h : i ∈ short P X lng) : i ∈ Weak.sel P X :=
  (Finset.mem_filter.1 h).1

section Acc
variable {Pt : Partition L} {P P' : Params} {W W' : GOver L Pt}
  {lng : W.gs.st.ord.idx → Prop} {lng' : W'.gs.st.ord.idx → Prop}

theorem accSet_iff (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')
    (i : W.gs.st.ord.idx) (t : ShellIx W.gs.st.aIdx) :
    (e.eo i, smap e.ea t) ∈ accSet P' W'.gs.st lng' ↔ (i, t) ∈ accSet P W.gs.st lng := by
  rw [mem_accSet, mem_accSet]
  exact and_congr (short_iff e hm hL i) (acc_iff e hm i t)

/-- **The accepted shells of the pass, renamed.** -/
def eAcc (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng') :
    AccIx P W.gs.st lng ≃ AccIx P' W'.gs.st lng' where
  toFun x := ⟨(e.eo x.1.1, smap e.ea x.1.2), (accSet_iff e hm hL x.1.1 x.1.2).2 x.2⟩
  invFun y := ⟨(e.eo.symm y.1.1, smap e.ea.symm y.1.2),
    (accSet_iff e hm hL (e.eo.symm y.1.1) (smap e.ea.symm y.1.2)).1 (by
      rw [Equiv.apply_symm_apply, smap_smap]
      simp only [Equiv.apply_symm_apply]
      rw [smap_id]
      exact y.2)⟩
  left_inv x := Subtype.ext (Prod.ext (e.eo.symm_apply_apply _)
    ((smapEquiv e.ea).symm_apply_apply x.1.2))
  right_inv y := Subtype.ext (Prod.ext (e.eo.apply_symm_apply _)
    ((smapEquiv e.ea).apply_symm_apply y.1.2))

theorem eAcc_tBook (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')
    (x : AccIx P W.gs.st lng) :
    Weak.tBook W'.gs.st (eAcc e hm hL x).1.1 (eAcc e hm hL x).1.2 = Weak.tBook W.gs.st x.1.1 x.1.2 :=
  tBook_eq e x.1.1 x.1.2

theorem eAcc_tGrade (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')
    (x : AccIx P W.gs.st lng) :
    Weak.tGrade P' W'.gs.st (eAcc e hm hL x).1.1 (eAcc e hm hL x).1.2 =
      Weak.tGrade P W.gs.st x.1.1 x.1.2 :=
  tGrade_eq e hm x.1.1 x.1.2

theorem eAcc_tWeight (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')
    (x : AccIx P W.gs.st lng) :
    Weak.tWeight P' W'.gs.st (eAcc e hm hL x).1.1 (eAcc e hm hL x).1.2 =
      Weak.tWeight P W.gs.st x.1.1 x.1.2 :=
  tWeight_eq e hm x.1.1 x.1.2

end Acc

/-! ## (f3) is carried by every renaming -/

section F3
variable {Pt : Partition L} {P P' : Params} {W W' : GOver L Pt}

/-- **The length half of W7ᶜ is carried.** -/
theorem admittedF_iff (e : RIsoO W W') (hm : SameMeta P P') (i : W.gs.st.ord.idx) :
    AdmittedF P' W'.gs.st (e.eo i) ↔ AdmittedF P W.gs.st i := by
  unfold AdmittedF
  constructor
  · intro h t ht
    exact (accepted_iff e hm i t).1 (h _ ((shells_iff e i t).2 ht))
  · intro h t' ht'
    obtain ⟨t, rfl⟩ := (smapEquiv e.ea).surjective t'
    have ht : t ∈ Weak.shells W.gs.st i := (shells_iff e i t).1 ht'
    exact (accepted_iff e hm i t).2 (h t ht)

/-- **Refusal under (f3) is carried by every renaming** (no hypothesis on answers). -/
theorem isLongF_iff (e : RIsoO W W') (hm : SameMeta P P') (i : W.gs.st.ord.idx) :
    IsLongF P' W'.gs.st (e.eo i) ↔ IsLongF P W.gs.st i := by
  unfold IsLongF
  rw [isLongPhys_iff e hm, crowded_iff e hm, admittedF_iff e hm]

end F3

/-- **`LngAgree` for (f3), along every renaming of `GState`s.** -/
theorem lngAgree_F {P P' : Params} {Y Y' : PW.GState L} (e : I1QRel.RIso Y Y') (hm : SameMeta P P') :
    LngAgree P e.eo (IsLongF P Y.st) (IsLongF P' Y'.st) := by
  obtain ⟨W', rfl, x, hx⟩ := RIso.exists_over e
  have hx' : x.eo = e.eo := eq_of_heq hx
  intro i _
  rw [← hx']
  exact isLongF_iff x hm i

end I1JNat
