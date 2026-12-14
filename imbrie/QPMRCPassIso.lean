import imbrie.QPMR
import imbrie.I1JIso
import imbrie.I1QOver
import imbrie.I1QWord
import imbrie.I1QNat

/-!
# QPMRCPassIso · the renaming of the completed weak pass `FC.cpassC` with a fixed seed pattern

Port of `I1JRZ` / `I1JIso` (`I1JPass.cpass`, rule primitives) to `FC.cpassC` with arbitrary
primitives `π`. The seed validity reads `R_i ≠ 0` (hence `π`), so the words are renamed here; the
accepted shells, `short`, `long`, `Rweight` are `I1JNat`'s (defeq types). The pattern hypothesis
`Pat`: `R'_{e i} ≠ 0 ↔ R_i ≠ 0` on the selected records; then `RWord ↦ RWord`, `ZWord ↦ ZWord`
and no summability is needed (`nres` is split along the two kinds).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QPMRCPassIso

open MBL PX PX.FC I1QOver I1QWord
open I1QNat (SameMeta sel_iff base_eq ogr' oan' owt' obk')

variable {L : ℕ} {Pt : Partition L} {P P' : Params} {W W' : GOver L Pt}
  {π : I1WPass.Prim W.gs.st} {π' : I1WPass.Prim W'.gs.st}
  {lng : W.gs.st.ord.idx → Prop} {lng' : W'.gs.st.ord.idx → Prop}

/-- **The seed pattern** `R'_{e i} ≠ 0 ↔ R_i ≠ 0` on the selected records. -/
def Pat (P P' : Params) (e : RIsoO W W') (π : I1WPass.Prim W.gs.st) (π' : I1WPass.Prim W'.gs.st)
    (lng : W.gs.st.ord.idx → Prop) (lng' : W'.gs.st.ord.idx → Prop) : Prop :=
  ∀ i ∈ Weak.sel P W.gs.st, (R P' W'.gs.st π' lng' (e.eo i) ≠ 0 ↔ R P W.gs.st π lng i ≠ 0)

theorem mem_sel_of_valid {P : Params} {X : State L} {π : I1WPass.Prim X} {lng : X.ord.idx → Prop} {i : X.ord.idx}
    {κ : Weak.SeedKind} (hv : ValidSeed P X π lng (i, κ)) (hκ : κ ≠ .unsel) : i ∈ Weak.sel P X := by
  cases κ with
  | unsel => exact absurd rfl hκ
  | diag => exact (Finset.mem_filter.1 hv).1
  | off => exact (Finset.mem_filter.1 hv).1
  | res => exact (Finset.mem_filter.1 hv.1).1
  | long => exact (Finset.mem_filter.1 hv.1).1

section Seeds
variable (e : RIsoO W W') (hm : SameMeta P P') (hL : I1JNat.LngAgree P e.eo lng lng')
  (hP : Pat P P' e π π' lng lng')
include e hm hL hP

theorem seeds_iff (i : W.gs.st.ord.idx) :
    e.eo i ∈ seeds P' W'.gs.st π' lng' ↔ i ∈ seeds P W.gs.st π lng := by
  unfold seeds
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (sel_iff e hm i).1 h1
    exact ⟨h1', (hP i h1').1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(sel_iff e hm i).2 h1, (hP i h1).2 h2⟩

theorem validSeed_iff (i : W.gs.st.ord.idx) (κ : Weak.SeedKind) :
    ValidSeed P' W'.gs.st π' lng' (e.eo i, κ) ↔ ValidSeed P W.gs.st π lng (i, κ) := by
  cases κ with
  | unsel => exact not_congr (sel_iff e hm i)
  | diag => exact I1JNat.short_iff e hm hL i
  | off => exact I1JNat.short_iff e hm hL i
  | res => exact and_congr (I1JNat.short_iff e hm hL i) (seeds_iff e hm hL hP i)
  | long => exact and_congr (I1JNat.long_iff e hm hL i) (seeds_iff e hm hL hP i)

/-- The seeds, renamed. -/
def eSeed : Seed P W.gs.st π lng ≃ Seed P' W'.gs.st π' lng' where
  toFun s := ⟨(e.eo s.1.1, s.1.2), (validSeed_iff e hm hL hP s.1.1 s.1.2).2 s.2⟩
  invFun s := ⟨(e.eo.symm s.1.1, s.1.2),
    (validSeed_iff e hm hL hP (e.eo.symm s.1.1) s.1.2).1 (by
      rw [Equiv.apply_symm_apply]; exact s.2)⟩
  left_inv s := Subtype.ext (Prod.ext (e.eo.symm_apply_apply _) rfl)
  right_inv s := Subtype.ext (Prod.ext (e.eo.apply_symm_apply _) rfl)

theorem eSeed_book (s : Seed P W.gs.st π lng) :
    sBook P' W'.gs.st π' lng' (eSeed e hm hL hP s) = sBook P W.gs.st π lng s := by
  rcases s with ⟨⟨i, κ⟩, hv⟩
  cases κ with
  | unsel => exact e.obk i
  | diag => exact e.obk i
  | off => exact e.obk i
  | res => exact base_eq e i
  | long => exact base_eq e i

theorem eSeed_weight (s : Seed P W.gs.st π lng) :
    sWeight P' W'.gs.st π' lng' (eSeed e hm hL hP s) = sWeight P W.gs.st π lng s := by
  rcases s with ⟨⟨i, κ⟩, hv⟩
  cases κ with
  | unsel => exact e.owt i
  | diag => exact e.owt i
  | off => exact congrArg (2 * ·) (e.owt i)
  | res => exact I1JNat.Rweight_eq e hm hL i (mem_sel_of_valid hv (by simp))
  | long => exact e.owt i

/-- **The words, renamed.** -/
def eWord : Word P W.gs.st π lng ≃ Word P' W'.gs.st π' lng' :=
  WordT.congr (S := Seed P W.gs.st π lng) (S' := Seed P' W'.gs.st π' lng')
    (A := AccIx P W.gs.st π lng) (A' := AccIx P' W'.gs.st π' lng')
    (K := fun s => sBook P W.gs.st π lng s) (K' := fun s => sBook P' W'.gs.st π' lng' s)
    (tb := fun x => Weak.tBook W.gs.st x.1.1 x.1.2) (tb' := fun x => Weak.tBook W'.gs.st x.1.1 x.1.2)
    (eSeed e hm hL hP) (I1JNat.eAcc e hm hL) (fun s => eSeed_book e hm hL hP s)
    (fun x => I1JNat.eAcc_tBook e hm hL x)

theorem wGrade_eq (w : Word P W.gs.st π lng) :
    wGrade P' W'.gs.st π' lng' (eWord e hm hL hP w) = wGrade P W.gs.st π lng w :=
  WordT.grade_congr (S := Seed P W.gs.st π lng) (S' := Seed P' W'.gs.st π' lng')
    (A := AccIx P W.gs.st π lng) (A' := AccIx P' W'.gs.st π' lng')
    (K := fun s => sBook P W.gs.st π lng s) (K' := fun s => sBook P' W'.gs.st π' lng' s)
    (tb := fun x => Weak.tBook W.gs.st x.1.1 x.1.2) (tb' := fun x => Weak.tBook W'.gs.st x.1.1 x.1.2)
    (eSeed e hm hL hP) (I1JNat.eAcc e hm hL) (fun s => eSeed_book e hm hL hP s)
    (fun x => I1JNat.eAcc_tBook e hm hL x)
    (sg := fun s => (W.gs.st.ord.entry s.1.1).grade) (sg' := fun s => (W'.gs.st.ord.entry s.1.1).grade)
    (tg := fun x => Weak.tGrade P W.gs.st x.1.1 x.1.2) (tg' := fun x => Weak.tGrade P' W'.gs.st x.1.1 x.1.2)
    (fun s => e.ogr s.1.1) (fun x => I1JNat.eAcc_tGrade e hm hL x) w

theorem wWeight_eq (w : Word P W.gs.st π lng) :
    wWeight P' W'.gs.st π' lng' (eWord e hm hL hP w) = wWeight P W.gs.st π lng w :=
  WordT.weight_congr (S := Seed P W.gs.st π lng) (S' := Seed P' W'.gs.st π' lng')
    (A := AccIx P W.gs.st π lng) (A' := AccIx P' W'.gs.st π' lng')
    (K := fun s => sBook P W.gs.st π lng s) (K' := fun s => sBook P' W'.gs.st π' lng' s)
    (tb := fun x => Weak.tBook W.gs.st x.1.1 x.1.2) (tb' := fun x => Weak.tBook W'.gs.st x.1.1 x.1.2)
    (eSeed e hm hL hP) (I1JNat.eAcc e hm hL) (fun s => eSeed_book e hm hL hP s)
    (fun x => I1JNat.eAcc_tBook e hm hL x)
    (sw := fun s => sWeight P W.gs.st π lng s) (sw' := fun s => sWeight P' W'.gs.st π' lng' s)
    (tw := fun x => Weak.tWeight P W.gs.st x.1.1 x.1.2) (tw' := fun x => Weak.tWeight P' W'.gs.st x.1.1 x.1.2)
    (fun s => eSeed_weight e hm hL hP s) (fun x => I1JNat.eAcc_tWeight e hm hL x) w

theorem wBook_eq (w : Word P W.gs.st π lng) :
    wBook P' W'.gs.st π' lng' (eWord e hm hL hP w) = wBook P W.gs.st π lng w :=
  WordT.book_congr (S := Seed P W.gs.st π lng) (S' := Seed P' W'.gs.st π' lng')
    (A := AccIx P W.gs.st π lng) (A' := AccIx P' W'.gs.st π' lng')
    (K := fun s => sBook P W.gs.st π lng s) (K' := fun s => sBook P' W'.gs.st π' lng' s)
    (tb := fun x => Weak.tBook W.gs.st x.1.1 x.1.2) (tb' := fun x => Weak.tBook W'.gs.st x.1.1 x.1.2)
    (eSeed e hm hL hP) (I1JNat.eAcc e hm hL) (fun s => eSeed_book e hm hL hP s)
    (fun x => I1JNat.eAcc_tBook e hm hL x) w

theorem wAnchor_eq (w : Word P W.gs.st π lng) :
    (W'.gs.st.ord.entry (eWord e hm hL hP w).2.1.1.1.1).anchor =
      (W.gs.st.ord.entry w.2.1.1.1.1).anchor := I1QNat.oan' e _

/-- The ordinary words, renamed. -/
def eOWord : OWord P W.gs.st π lng ≃ OWord P' W'.gs.st π' lng' :=
  Equiv.subtypeEquiv (eWord e hm hL hP) fun w => by
    show PW.OrdKind w.2.1.1.1.2 = true ↔ PW.OrdKind w.2.1.1.1.2 = true
    exact Iff.rfl

/-- The `R`-words, renamed. -/
def eRWord : RWord P W.gs.st π lng ≃ RWord P' W'.gs.st π' lng' :=
  Equiv.subtypeEquiv (eWord e hm hL hP) fun w => by
    show ¬ PW.OrdKind w.2.1.1.1.2 = true ↔ ¬ PW.OrdKind w.2.1.1.1.2 = true
    exact Iff.rfl

/-! ### Pending words and (ZN) words -/

/-- The (ZN) seeds, renamed. -/
def eZSeed : ZSeed P W.gs.st π lng ≃ ZSeed P' W'.gs.st π' lng' where
  toFun z := ⟨e.eo z.1, (sel_iff e hm z.1).2 z.2.1, by
    have h := not_congr (hP z.1 z.2.1)
    simp only [not_not] at h
    exact h.2 z.2.2⟩
  invFun z := ⟨e.eo.symm z.1, by
      have := z.2.1
      rw [← e.eo.apply_symm_apply z.1] at this
      exact (sel_iff e hm _).1 this, by
      have h1 : e.eo.symm z.1 ∈ Weak.sel P W.gs.st := by
        have := z.2.1
        rw [← e.eo.apply_symm_apply z.1] at this
        exact (sel_iff e hm _).1 this
      have h := not_congr (hP _ h1)
      simp only [not_not] at h
      apply h.1
      rw [Equiv.apply_symm_apply]
      exact z.2.2⟩
  left_inv z := Subtype.ext (e.eo.symm_apply_apply _)
  right_inv z := Subtype.ext (e.eo.apply_symm_apply _)

/-- **The (ZN) words, renamed.** -/
def eZWord : ZWord P W.gs.st π lng ≃ ZWord P' W'.gs.st π' lng' :=
  WordT.congr (S := ZSeed P W.gs.st π lng) (S' := ZSeed P' W'.gs.st π' lng')
    (A := AccIx P W.gs.st π lng) (A' := AccIx P' W'.gs.st π' lng')
    (K := fun z => Weak.base W.gs.st z.1) (K' := fun z => Weak.base W'.gs.st z.1)
    (tb := fun x => Weak.tBook W.gs.st x.1.1 x.1.2) (tb' := fun x => Weak.tBook W'.gs.st x.1.1 x.1.2)
    (eZSeed e hm hP) (I1JNat.eAcc e hm hL) (fun z => base_eq e z.1)
    (fun x => I1JNat.eAcc_tBook e hm hL x)

/-- **The words of the old pending records, renamed.** -/
def eQWord : QWord P W.gs.st π lng ≃ QWord P' W'.gs.st π' lng' :=
  WordT.congr (S := W.gs.st.pend.idx) (S' := W'.gs.st.pend.idx)
    (A := AccIx P W.gs.st π lng) (A' := AccIx P' W'.gs.st π' lng')
    (K := fun q => (W.gs.st.pend.entry q).base) (K' := fun q => (W'.gs.st.pend.entry q).base)
    (tb := fun x => Weak.tBook W.gs.st x.1.1 x.1.2) (tb' := fun x => Weak.tBook W'.gs.st x.1.1 x.1.2)
    e.ep (I1JNat.eAcc e hm hL) (fun q => e.pbs q) (fun x => I1JNat.eAcc_tBook e hm hL x)

theorem zGrade_eq (w : ZWord P W.gs.st π lng) :
    zGrade P' W'.gs.st π' lng' (eZWord e hm hL hP w) = zGrade P W.gs.st π lng w :=
  WordT.grade_congr (S := ZSeed P W.gs.st π lng) (S' := ZSeed P' W'.gs.st π' lng')
    (A := AccIx P W.gs.st π lng) (A' := AccIx P' W'.gs.st π' lng')
    (K := fun z => Weak.base W.gs.st z.1) (K' := fun z => Weak.base W'.gs.st z.1)
    (tb := fun x => Weak.tBook W.gs.st x.1.1 x.1.2) (tb' := fun x => Weak.tBook W'.gs.st x.1.1 x.1.2)
    (eZSeed e hm hP) (I1JNat.eAcc e hm hL) (fun z => base_eq e z.1)
    (fun x => I1JNat.eAcc_tBook e hm hL x) (sg := fun z => (W.gs.st.ord.entry z.1).grade) (sg' := fun z => (W'.gs.st.ord.entry z.1).grade)
    (tg := fun x => Weak.tGrade P W.gs.st x.1.1 x.1.2) (tg' := fun x => Weak.tGrade P' W'.gs.st x.1.1 x.1.2)
    (fun z => e.ogr z.1) (fun x => I1JNat.eAcc_tGrade e hm hL x) w

theorem zWeight_eq (w : ZWord P W.gs.st π lng) :
    zWeight P' W'.gs.st π' lng' (eZWord e hm hL hP w) = zWeight P W.gs.st π lng w :=
  WordT.weight_congr (S := ZSeed P W.gs.st π lng) (S' := ZSeed P' W'.gs.st π' lng')
    (A := AccIx P W.gs.st π lng) (A' := AccIx P' W'.gs.st π' lng')
    (K := fun z => Weak.base W.gs.st z.1) (K' := fun z => Weak.base W'.gs.st z.1)
    (tb := fun x => Weak.tBook W.gs.st x.1.1 x.1.2) (tb' := fun x => Weak.tBook W'.gs.st x.1.1 x.1.2)
    (eZSeed e hm hP) (I1JNat.eAcc e hm hL) (fun z => base_eq e z.1)
    (fun x => I1JNat.eAcc_tBook e hm hL x) (sw := fun z => Rweight P W.gs.st π lng z.1) (sw' := fun z => Rweight P' W'.gs.st π' lng' z.1)
    (tw := fun x => Weak.tWeight P W.gs.st x.1.1 x.1.2) (tw' := fun x => Weak.tWeight P' W'.gs.st x.1.1 x.1.2)
    (fun z => I1JNat.Rweight_eq e hm hL z.1 z.2.1) (fun x => I1JNat.eAcc_tWeight e hm hL x) w

theorem zExt_eq (w : ZWord P W.gs.st π lng) :
    zExt P' W'.gs.st π' lng' (eZWord e hm hL hP w) = zExt P W.gs.st π lng w :=
  WordT.book_congr (S := ZSeed P W.gs.st π lng) (S' := ZSeed P' W'.gs.st π' lng')
    (A := AccIx P W.gs.st π lng) (A' := AccIx P' W'.gs.st π' lng')
    (K := fun z => Weak.base W.gs.st z.1) (K' := fun z => Weak.base W'.gs.st z.1)
    (tb := fun x => Weak.tBook W.gs.st x.1.1 x.1.2) (tb' := fun x => Weak.tBook W'.gs.st x.1.1 x.1.2)
    (eZSeed e hm hP) (I1JNat.eAcc e hm hL) (fun z => base_eq e z.1)
    (fun x => I1JNat.eAcc_tBook e hm hL x) w

theorem qGrade_eq (w : QWord P W.gs.st π lng) :
    qGrade P' W'.gs.st π' lng' (eQWord e hm hL w) = qGrade P W.gs.st π lng w :=
  WordT.grade_congr (S := W.gs.st.pend.idx) (S' := W'.gs.st.pend.idx)
    (A := AccIx P W.gs.st π lng) (A' := AccIx P' W'.gs.st π' lng')
    (K := fun q => (W.gs.st.pend.entry q).base) (K' := fun q => (W'.gs.st.pend.entry q).base)
    (tb := fun x => Weak.tBook W.gs.st x.1.1 x.1.2) (tb' := fun x => Weak.tBook W'.gs.st x.1.1 x.1.2)
    e.ep (I1JNat.eAcc e hm hL) (fun q => e.pbs q) (fun x => I1JNat.eAcc_tBook e hm hL x)
    (sg := fun q => (W.gs.st.pend.entry q).grade) (sg' := fun q => (W'.gs.st.pend.entry q).grade)
    (tg := fun x => Weak.tGrade P W.gs.st x.1.1 x.1.2) (tg' := fun x => Weak.tGrade P' W'.gs.st x.1.1 x.1.2)
    (fun q => e.pgr q) (fun x => I1JNat.eAcc_tGrade e hm hL x) w

theorem qWeight_eq (w : QWord P W.gs.st π lng) :
    qWeight P' W'.gs.st π' lng' (eQWord e hm hL w) = qWeight P W.gs.st π lng w :=
  WordT.weight_congr (S := W.gs.st.pend.idx) (S' := W'.gs.st.pend.idx)
    (A := AccIx P W.gs.st π lng) (A' := AccIx P' W'.gs.st π' lng')
    (K := fun q => (W.gs.st.pend.entry q).base) (K' := fun q => (W'.gs.st.pend.entry q).base)
    (tb := fun x => Weak.tBook W.gs.st x.1.1 x.1.2) (tb' := fun x => Weak.tBook W'.gs.st x.1.1 x.1.2)
    e.ep (I1JNat.eAcc e hm hL) (fun q => e.pbs q) (fun x => I1JNat.eAcc_tBook e hm hL x)
    (sw := fun q => (W.gs.st.pend.entry q).weight) (sw' := fun q => (W'.gs.st.pend.entry q).weight)
    (tw := fun x => Weak.tWeight P W.gs.st x.1.1 x.1.2) (tw' := fun x => Weak.tWeight P' W'.gs.st x.1.1 x.1.2)
    (fun q => e.pwt q) (fun x => I1JNat.eAcc_tWeight e hm hL x) w

theorem qExt_eq (w : QWord P W.gs.st π lng) :
    qExt P' W'.gs.st π' lng' (eQWord e hm hL w) = qExt P W.gs.st π lng w :=
  WordT.book_congr (S := W.gs.st.pend.idx) (S' := W'.gs.st.pend.idx)
    (A := AccIx P W.gs.st π lng) (A' := AccIx P' W'.gs.st π' lng')
    (K := fun q => (W.gs.st.pend.entry q).base) (K' := fun q => (W'.gs.st.pend.entry q).base)
    (tb := fun x => Weak.tBook W.gs.st x.1.1 x.1.2) (tb' := fun x => Weak.tBook W'.gs.st x.1.1 x.1.2)
    e.ep (I1JNat.eAcc e hm hL) (fun q => e.pbs q) (fun x => I1JNat.eAcc_tBook e hm hL x) w

/-- The new pending records, renamed. -/
def eNew : NewIdx P W.gs.st π lng ≃ NewIdx P' W'.gs.st π' lng' :=
  Equiv.sumCongr (I1QRZ.eSel e hm) (Equiv.sumCongr (eRWord e hm hL hP) (eQWord e hm hL))

/-- **The pending records after the pass, renamed.** -/
def ePend : (pendWZ P W.gs.st π lng).idx ≃ (pendWZ P' W'.gs.st π' lng').idx :=
  Equiv.sumCongr (Equiv.sumCongr e.ep (eNew e hm hL hP)) (eZWord e hm hL hP)

/-- The metadata of the new records are carried. -/
theorem eNew_meta (n : NewIdx P W.gs.st π lng) :
    (newEntry P' W'.gs.st π' lng' (eNew e hm hL hP n)).grade = (newEntry P W.gs.st π lng n).grade ∧
    (newEntry P' W'.gs.st π' lng' (eNew e hm hL hP n)).anchor = (newEntry P W.gs.st π lng n).anchor ∧
    (newEntry P' W'.gs.st π' lng' (eNew e hm hL hP n)).weight = (newEntry P W.gs.st π lng n).weight ∧
    (newEntry P' W'.gs.st π' lng' (eNew e hm hL hP n)).book = (newEntry P W.gs.st π lng n).book ∧
    (newEntry P' W'.gs.st π' lng' (eNew e hm hL hP n)).base = (newEntry P W.gs.st π lng n).base := by
  rcases n with i | w | w
  · exact ⟨e.ogr i.1, e.oan i.1, I1JNat.Rweight_eq e hm hL i.1 i.2, e.obk i.1, base_eq e i.1⟩
  · exact ⟨wGrade_eq e hm hL hP w.1, wAnchor_eq e hm hL hP w.1, wWeight_eq e hm hL hP w.1,
      wBook_eq e hm hL hP w.1, wBook_eq e hm hL hP w.1⟩
  · exact ⟨qGrade_eq e hm hL hP w, e.pan w.2.1.1, qWeight_eq e hm hL hP w, qExt_eq e hm hL hP w,
      qExt_eq e hm hL hP w⟩

theorem ePend_meta (x : (pendWZ P W.gs.st π lng).idx) :
    ((pendWZ P' W'.gs.st π' lng').entry (ePend e hm hL hP x)).grade =
        ((pendWZ P W.gs.st π lng).entry x).grade ∧
      ((pendWZ P' W'.gs.st π' lng').entry (ePend e hm hL hP x)).anchor =
        ((pendWZ P W.gs.st π lng).entry x).anchor ∧
      ((pendWZ P' W'.gs.st π' lng').entry (ePend e hm hL hP x)).weight =
        ((pendWZ P W.gs.st π lng).entry x).weight ∧
      ((pendWZ P' W'.gs.st π' lng').entry (ePend e hm hL hP x)).book =
        ((pendWZ P W.gs.st π lng).entry x).book ∧
      ((pendWZ P' W'.gs.st π' lng').entry (ePend e hm hL hP x)).base =
        ((pendWZ P W.gs.st π lng).entry x).base := by
  rcases x with (q | n) | z
  · exact ⟨e.pgr q, e.pan q, e.pwt q, e.pbk q, e.pbs q⟩
  · exact eNew_meta e hm hL hP n
  · exact ⟨zGrade_eq e hm hL hP z, I1QNat.oan' e z.2.1.1.1, zWeight_eq e hm hL hP z, zExt_eq e hm hL hP z,
      zExt_eq e hm hL hP z⟩

/-- **`N^R` after the pass is carried** (no summability: the sums are split along the two kinds). -/
theorem nres_eq : (wstateZ P' W'.gs.st π' lng').Nres = (wstateZ P W.gs.st π lng).Nres := by
  funext y p
  have h1 : ∀ n, (newEntry P' W'.gs.st π' lng' (eNew e hm hL hP n)).resW y p =
      (newEntry P W.gs.st π lng n).resW y p := by
    intro n
    obtain ⟨a, b, c, -, -⟩ := eNew_meta e hm hL hP n
    unfold PRecord.resW
    rw [a, b, c]
  have h2 : ∀ z, (zRec P' W'.gs.st π' lng' (eZWord e hm hL hP z)).resW y p =
      (zRec P W.gs.st π lng z).resW y p := by
    intro z
    obtain ⟨a, b, c, -, -⟩ := ePend_meta e hm hL hP (Sum.inr z)
    have a' : (zRec P' W'.gs.st π' lng' (eZWord e hm hL hP z)).grade =
      (zRec P W.gs.st π lng z).grade := a
    have b' : (zRec P' W'.gs.st π' lng' (eZWord e hm hL hP z)).anchor =
      (zRec P W.gs.st π lng z).anchor := b
    have c' : (zRec P' W'.gs.st π' lng' (eZWord e hm hL hP z)).weight =
      (zRec P W.gs.st π lng z).weight := c
    unfold PRecord.resW
    rw [a', b', c']
  show (W'.gs.st.Nres y p + ∑' n' : NewIdx P' W'.gs.st π' lng', (newEntry P' W'.gs.st π' lng' n').resW y p) +
      ∑' z' : ZWord P' W'.gs.st π' lng', (zRec P' W'.gs.st π' lng' z').resW y p =
    (W.gs.st.Nres y p + ∑' n : NewIdx P W.gs.st π lng, (newEntry P W.gs.st π lng n).resW y p) +
      ∑' z : ZWord P W.gs.st π lng, (zRec P W.gs.st π lng z).resW y p
  rw [← (eNew e hm hL hP).tsum_eq (fun n' => (newEntry P' W'.gs.st π' lng' n').resW y p),
    ← (eZWord e hm hL hP).tsum_eq (fun z' => (zRec P' W'.gs.st π' lng' z').resW y p)]
  simp only [h1, h2]
  rw [show W'.sv.Nres y p = W.sv.Nres y p from congrFun (congrFun e.Nres y) p]

/-- The state after the pass, on the same partition. -/
def passO (P : Params) (W : GOver L Pt) (π : I1WPass.Prim W.gs.st) (lng : W.gs.st.ord.idx → Prop) :
    GOver L Pt :=
  GOver.of (cpassC P W.gs π lng)

/-- The short records (promoted atoms), renamed. -/
def eShortF : {i // i ∈ short P W.gs.st π lng} ≃ {i // i ∈ short P' W'.gs.st π' lng'} :=
  Equiv.subtypeEquiv e.eo fun i => (I1JNat.short_iff e hm hL i).symm

/-- The unselected records, renamed. -/
def eNotSelF : {i // i ∉ Weak.sel P W.gs.st} ≃ {i // i ∉ Weak.sel P' W'.gs.st} :=
  Equiv.subtypeEquiv e.eo fun i => not_congr (sel_iff e hm i).symm

/-- **The renaming after the pass** (field by field). -/
def passIso : RIsoO (passO P W π lng) (passO P' W' π' lng') where
  ea := Equiv.sumCongr e.ea (eShortF e hm hL)
  eo := Equiv.sumCongr (eNotSelF e hm) (eOWord e hm hL hP)
  ep := ePend e hm hL hP
  eg := Equiv.sumCongr e.eg (I1QRZ.eSel e hm)
  k := e.k
  isPart := e.isPart
  plus := e.plus
  akind := by
    rintro (j | i)
    · exact e.akind j
    · show I1ZDefs.eraseρ (I1WPass.promote W'.gs.st π' (e.eo i.1)).kind =
        I1ZDefs.eraseρ (I1WPass.promote W.gs.st π i.1).kind
      simp only [I1WPass.promote, I1ZDefs.eraseρ, ogr' e, oan' e, owt' e, obk' e]
  abook := by
    rintro (j | i)
    · exact e.abook j
    · exact e.obk i.1
  ogr := by
    rintro (i | w)
    · exact e.ogr i.1
    · exact wGrade_eq e hm hL hP w.1
  oan := by
    rintro (i | w)
    · exact e.oan i.1
    · exact wAnchor_eq e hm hL hP w.1
  owt := by
    rintro (i | w)
    · exact e.owt i.1
    · exact wWeight_eq e hm hL hP w.1
  obk := by
    rintro (i | w)
    · exact e.obk i.1
    · exact wBook_eq e hm hL hP w.1
  pgr q := (ePend_meta e hm hL hP q).1
  pan q := (ePend_meta e hm hL hP q).2.1
  pwt q := (ePend_meta e hm hL hP q).2.2.1
  pbk q := (ePend_meta e hm hL hP q).2.2.2.1
  pbs q := (ePend_meta e hm hL hP q).2.2.2.2
  Npos := I1JIso.npos_eq e hm hL
  Nres := nres_eq e hm hL hP
  gI := by
    rintro (r | i)
    · exact e.gI r
    · show Pt.phys (Weak.base W'.gs.st (e.eo i.1)) = Pt.phys (Weak.base W.gs.st i.1)
      rw [base_eq e i.1]
  gn := by
    rintro (r | i)
    · exact e.gn r
    · exact e.ogr i.1
  glive := by
    rintro (r | i)
    · exact e.glive r
    · rfl
  orig := by
    rintro ((q | i | r | w) | z)
    · show Sum.inl (W'.gs.orig (e.ep q)) = Sum.inl (e.eg (W.gs.orig q))
      rw [e.orig]
    · rfl
    · rfl
    · show Sum.inl (W'.gs.orig (e.ep w.2.1.1)) = Sum.inl (e.eg (W.gs.orig w.2.1.1))
      rw [e.orig]
    · rfl

end Seeds

/-! ## Raw formulas of the new operators -/

section Form
variable (P : Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)

/-- The nest `[Â_{t_m}, … [Â_{t_1}, F₀]]` over a raw list of shells. -/
def nestR (F₀ : Op L) (l : List (X.ord.idx × ShellIx X.aIdx)) : Op L :=
  l.foldl (fun Y t => comm (I1WPass.Ahat P X π t.1 t.2) Y) F₀

theorem nest_eq {m : ℕ} (F₀ : Op L) (w : Fin m → AccIx P X π lng) :
    nest P X π lng F₀ w = nestR P X π F₀ (List.ofFn fun k => (w k).1) := by
  unfold nest nestR
  rw [← List.foldl_map (f := fun t : AccIx P X π lng => t.1)
    (g := fun Y (t : X.ord.idx × ShellIx X.aIdx) => comm (I1WPass.Ahat P X π t.1 t.2) Y), List.map_ofFn]
  rfl

/-- The seed operator of a raw seed. -/
def sOpR (s : X.ord.idx × Weak.SeedKind) : Op L :=
  match s.2 with
  | .unsel => (X.ord.entry s.1).op
  | .diag => π.gd s.1
  | .off => I1WPass.goff X π s.1
  | .res => R P X π lng s.1
  | .long => (X.ord.entry s.1).op

/-- The coefficient of a word of a raw seed kind. -/
def coefR (κ : Weak.SeedKind) (m : ℕ) : ℝ :=
  match κ with
  | .off => m / (m + 1).factorial
  | .res => 1 / (m + 1).factorial
  | _ => 1 / m.factorial

def wOpR (s : X.ord.idx × Weak.SeedKind) (m : ℕ) (l : List (X.ord.idx × ShellIx X.aIdx)) : Op L :=
  ((coefR s.2 m : ℝ) : ℂ) • nestR P X π (sOpR P X π lng s) l

theorem wOp_eq (w : Word P X π lng) :
    wOp P X π lng w = wOpR P X π lng w.2.1.1.1 w.1 (List.ofFn fun k => (w.2.1.2 k).1) := by
  unfold wOp wOpR
  rw [nest_eq]
  rfl

def qOpR (F₀ : Op L) (m : ℕ) (l : List (X.ord.idx × ShellIx X.aIdx)) : Op L :=
  (((1 : ℝ) / m.factorial : ℝ) : ℂ) • nestR P X π F₀ l

theorem qOp_eq (w : QWord P X π lng) :
    qOp P X π lng w = qOpR P X π (X.pend.entry w.2.1.1).op w.1 (List.ofFn fun k => (w.2.1.2 k).1) := by
  unfold qOp qOpR
  rw [nest_eq]

def zOpR (i : X.ord.idx) (m : ℕ) (l : List (X.ord.idx × ShellIx X.aIdx)) : Op L :=
  ((if lng i then (1 : ℝ) / m.factorial else 1 / (m + 1).factorial : ℝ) : ℂ) •
    nestR P X π (R P X π lng i) l

theorem zOp_eq (w : ZWord P X π lng) :
    zOp P X π lng w = zOpR P X π lng w.2.1.1.1 w.1 (List.ofFn fun k => (w.2.1.2 k).1) := by
  unfold zOp zOpR zCoef
  rw [nest_eq]

end Form

/-! ## The renaming of the pass at the level of `RIso`, with the values of the new records -/

theorem exists_over' {Y Y' : PX.PW.GState L} (e : I1QRel.RIso Y Y') :
    ∃ W' : GOver L Y.st.part, W'.gs = Y' ∧ ∃ x : RIsoO (GOver.of Y) W',
      HEq x.ea e.ea ∧ HEq x.eo e.eo ∧ HEq x.ep e.ep ∧ HEq x.eg e.eg := by
  obtain ⟨W', rfl⟩ := GOver.exists_eq e.part_eq
  obtain ⟨x, hxa, hxo, hxp, hxg⟩ := RIso.exists_toO (W := GOver.of Y) (W' := W') e
  exact ⟨W', rfl, x, heq_of_eq hxa, heq_of_eq hxo, heq_of_eq hxp, heq_of_eq hxg⟩

/-- **The pass preserves the relation** along a renaming that preserves the seed pattern, with the
values of the renamed records written in terms of the second state (raw formulas). -/
theorem passRIso {Y Y' : PX.PW.GState L} (e : I1QRel.RIso Y Y') {P P' : Params} (hm : SameMeta P P')
    (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st) (lng : Y.st.ord.idx → Prop)
    (lng' : Y'.st.ord.idx → Prop) (hL : I1JNat.LngAgree P e.eo lng lng')
    (hP : ∀ i ∈ Weak.sel P Y.st, (R P' Y'.st π' lng' (e.eo i) ≠ 0 ↔ R P Y.st π lng i ≠ 0)) :
    ∃ r : I1QRel.RIso (cpassC P Y π lng) (cpassC P' Y' π' lng'),
      (∀ j, ((cpassC P' Y' π' lng').st.atom (r.ea (Sum.inl j))) = Y'.st.atom (e.ea j)) ∧
      (∀ i : {i // i ∈ short P Y.st π lng},
        ((cpassC P' Y' π' lng').st.atom (r.ea (Sum.inr i))).op = π'.gd (e.eo i.1) ∧
        QPMR.kρ ((cpassC P' Y' π' lng').st.atom (r.ea (Sum.inr i))).kind = 0) ∧
      (∀ i : {i // i ∉ Weak.sel P Y.st},
        ((cpassC P' Y' π' lng').st.ord.entry (r.eo (Sum.inl i))) = Y'.st.ord.entry (e.eo i.1)) ∧
      (∀ w : OWord P Y.st π lng,
        ((cpassC P' Y' π' lng').st.ord.entry (r.eo (Sum.inr w))).op =
          wOpR P' Y'.st π' lng' (e.eo w.1.2.1.1.1.1, w.1.2.1.1.1.2) w.1.1
            (List.ofFn fun k => (e.eo (w.1.2.1.2 k).1.1, I1QNat.smap e.ea (w.1.2.1.2 k).1.2))) ∧
      (∀ q, ((cpassC P' Y' π' lng').st.pend.entry (r.ep (Sum.inl (Sum.inl q)))) =
        Y'.st.pend.entry (e.ep q)) ∧
      (∀ i : {i // i ∈ Weak.sel P Y.st},
        ((cpassC P' Y' π' lng').st.pend.entry (r.ep (Sum.inl (Sum.inr (Sum.inl i))))).op =
          R P' Y'.st π' lng' (e.eo i.1)) ∧
      (∀ w : RWord P Y.st π lng,
        ((cpassC P' Y' π' lng').st.pend.entry (r.ep (Sum.inl (Sum.inr (Sum.inr (Sum.inl w)))))).op =
          wOpR P' Y'.st π' lng' (e.eo w.1.2.1.1.1.1, w.1.2.1.1.1.2) w.1.1
            (List.ofFn fun k => (e.eo (w.1.2.1.2 k).1.1, I1QNat.smap e.ea (w.1.2.1.2 k).1.2))) ∧
      (∀ w : QWord P Y.st π lng,
        ((cpassC P' Y' π' lng').st.pend.entry (r.ep (Sum.inl (Sum.inr (Sum.inr (Sum.inr w)))))).op =
          qOpR P' Y'.st π' (Y'.st.pend.entry (e.ep w.2.1.1)).op w.1
            (List.ofFn fun k => (e.eo (w.2.1.2 k).1.1, I1QNat.smap e.ea (w.2.1.2 k).1.2))) ∧
      (∀ z : ZWord P Y.st π lng,
        ((cpassC P' Y' π' lng').st.pend.entry (r.ep (Sum.inr z))).op =
          zOpR P' Y'.st π' lng' (e.eo z.2.1.1.1) z.1
            (List.ofFn fun k => (e.eo (z.2.1.2 k).1.1, I1QNat.smap e.ea (z.2.1.2 k).1.2))) ∧
      (∀ c, (cpassC P' Y' π' lng').st.gate (QPMR.cellE r c) = Y'.st.gate (QPMR.cellE e c)) := by
  obtain ⟨W', rfl, x, hxa, hxo, hxp, -⟩ := exists_over' e
  replace hxa := eq_of_heq hxa
  replace hxo := eq_of_heq hxo
  replace hxp := eq_of_heq hxp
  have hL' : I1JNat.LngAgree P x.eo lng lng' := hxo.symm ▸ hL
  have hP' : Pat P P' x π π' lng lng' := fun i hi => hxo.symm ▸ hP i hi
  refine ⟨(passIso x hm hL' hP').toRIso,
    fun j => congrArg W'.gs.st.atom (congrArg (· j) hxa),
    fun i => ⟨congrArg π'.gd (congrArg (· i.1) hxo), rfl⟩,
    fun i => congrArg W'.gs.st.ord.entry (congrArg (· i.1) hxo),
    fun w => (wOp_eq P' W'.gs.st π' lng' (eWord x hm hL' hP' w.1)).trans (by rw [← hxa, ← hxo]; rfl),
    fun q => congrArg W'.gs.st.pend.entry (congrArg (· q) hxp),
    fun i => congrArg (R P' W'.gs.st π' lng') (congrArg (· i.1) hxo),
    fun w => (wOp_eq P' W'.gs.st π' lng' (eWord x hm hL' hP' w.1)).trans (by rw [← hxa, ← hxo]; rfl),
    fun w => (qOp_eq P' W'.gs.st π' lng' (eQWord x hm hL' w)).trans (by rw [← hxa, ← hxo, ← hxp]; rfl),
    fun z => (zOp_eq P' W'.gs.st π' lng' (eZWord x hm hL' hP' z)).trans (by rw [← hxa, ← hxo]; rfl),
    fun _ => rfl⟩

end QPMRCPassIso
