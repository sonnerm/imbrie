import imbrie.I1JNat
import imbrie.I1JPass
import imbrie.I1QNat
import imbrie.I1QOver
import imbrie.I1QRZ
import imbrie.I1QWord

/-! # I1JRZ · the words of `cpass`: the `RWord`/`ZWord` split disappears (stage J-2)

Round `i1c`, worker Z4. Log `I1J_log.md` §J-2. A port of `I1QRZ` (worker Z3) from the rule's pass
`RP.gpassZ` to the pass `I1JPass.cpass P Y lng` with an arbitrary refusal predicate `lng`; the
statements and proofs are `I1QRZ`'s with `Weak.IsLong` replaced by `lng` and the admission
hypothesis `AdmAgree` by `I1JNat.LngAgree`.

**Within one state** (`rz`): the words of a selected `g` are `RWord`s (seed kind `res` or `long`,
which needs `R_g ≠ 0`) when `R_g ≠ 0` and `ZWord`s when `R_g = 0`; both are "`g`, then `m ≥ 1`
accepted shells retained against `B_g`" (`PWD`, no vanishing test), with the same metadata.

**Across two related states** (`GOver`, `RIsoO`, refusal answers agreeing on the selected records):
the ordinary words (`eOW`), the words of old pending records (`eQ`) and the words of the selected
records (`eRZ`, through `PWD`) are renamed with their metadata; the selected records themselves are
`I1QRZ.eSel` (selection does not read refusal). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1JRZ

open PX I1QOver I1QWord I1JPass I1JNat
open I1QNat (SameMeta sel_iff base_eq)
open I1QRZ (SelT eSel)

variable {L : ℕ}

/-! ## Within one state -/

section One
variable (P : Params) (X : State L) (lng : X.ord.idx → Prop)

abbrev tbX : AccIx P X lng → Finset (Fin X.part.n) := fun x => Weak.tBook X x.1.1 x.1.2
abbrev tgX : AccIx P X lng → ℕ := fun x => Weak.tGrade P X x.1.1 x.1.2
abbrev twX : AccIx P X lng → ℝ := fun x => Weak.tWeight P X x.1.1 x.1.2

/-- Seeds of the ordinary kinds (`W`, `g^d`, `g^off`). -/
abbrev OSeed : Type := {s : Seed P X lng // PW.OrdKind s.1.2 = true}
/-- Seeds of the pending kinds (`R_g`, refused `F_g`). -/
abbrev NSeed : Type := {s : Seed P X lng // ¬ PW.OrdKind s.1.2 = true}
/-- Selected records with a nonzero residual. -/
abbrev NZ : Type := {i : X.ord.idx // i ∈ Weak.sel P X ∧ R P X lng i ≠ 0}

/-- **The words of the selected records, with no vanishing test.** -/
abbrev PWD : Type := WordT (SelT P X) (AccIx P X lng) (fun i => Weak.base X i.1) (tbX P X lng)

def oSub : OWord P X lng ≃
    WordT (OSeed P X lng) (AccIx P X lng) (fun s => sBook P X lng s.1) (tbX P X lng) :=
  WordT.subSeed (S := Seed P X lng) (A := AccIx P X lng) (K := sBook P X lng) (tb := tbX P X lng)
    (fun s => PW.OrdKind s.1.2 = true)

def rSub : RWord P X lng ≃
    WordT (NSeed P X lng) (AccIx P X lng) (fun s => sBook P X lng s.1) (tbX P X lng) :=
  WordT.subSeed (S := Seed P X lng) (A := AccIx P X lng) (K := sBook P X lng) (tb := tbX P X lng)
    (fun s => ¬ PW.OrdKind s.1.2 = true)

theorem nseed_mem (s : NSeed P X lng) : s.1.1.1 ∈ Weak.sel P X ∧ R P X lng s.1.1.1 ≠ 0 := by
  rcases s with ⟨⟨⟨i, κ⟩, hv⟩, hk⟩
  cases κ with
  | unsel => exact absurd rfl hk
  | diag => exact absurd rfl hk
  | off => exact absurd rfl hk
  | res =>
    simp only [ValidSeed] at hv
    exact Finset.mem_filter.1 hv.2
  | long =>
    simp only [ValidSeed] at hv
    exact Finset.mem_filter.1 hv.2

/-- **A pending seed is its selected record**: the kind is `long` iff the record is refused. -/
def nseedEquiv : NSeed P X lng ≃ NZ P X lng where
  toFun s := ⟨s.1.1.1, nseed_mem P X lng s⟩
  invFun i := ⟨⟨(i.1, if lng i.1 then .long else .res), by
      by_cases h : lng i.1
      · simp only [h, ↓reduceIte, ValidSeed]
        exact ⟨Finset.mem_filter.2 ⟨i.2.1, h⟩, Finset.mem_filter.2 i.2⟩
      · simp only [h, ↓reduceIte, ValidSeed]
        exact ⟨Finset.mem_filter.2 ⟨i.2.1, h⟩, Finset.mem_filter.2 i.2⟩⟩, by
      by_cases h : lng i.1 <;> simp [h, PW.OrdKind]⟩
  left_inv s := by
    rcases s with ⟨⟨⟨i, κ⟩, hv⟩, hk⟩
    apply Subtype.ext
    apply Subtype.ext
    show (i, if lng i then Weak.SeedKind.long else Weak.SeedKind.res) = (i, κ)
    cases κ with
    | unsel => exact absurd rfl hk
    | diag => exact absurd rfl hk
    | off => exact absurd rfl hk
    | res =>
      simp only [ValidSeed] at hv
      have h : ¬ lng i := (Finset.mem_filter.1 hv.1).2
      simp only [h, ↓reduceIte]
    | long =>
      simp only [ValidSeed] at hv
      have h : lng i := (Finset.mem_filter.1 hv.1).2
      simp only [h, ↓reduceIte]
  right_inv _ := rfl

theorem nseed_base (s : NSeed P X lng) :
    Weak.base X (nseedEquiv P X lng s).1 = sBook P X lng s.1 := by
  rcases s with ⟨⟨⟨i, κ⟩, hv⟩, hk⟩
  cases κ with
  | unsel => exact absurd rfl hk
  | diag => exact absurd rfl hk
  | off => exact absurd rfl hk
  | res => rfl
  | long => rfl

theorem nseed_weight (s : NSeed P X lng) :
    Rweight P X lng (nseedEquiv P X lng s).1 = sWeight P X lng s.1 := by
  rcases s with ⟨⟨⟨i, κ⟩, hv⟩, hk⟩
  cases κ with
  | unsel => exact absurd rfl hk
  | diag => exact absurd rfl hk
  | off => exact absurd rfl hk
  | res => rfl
  | long =>
    simp only [ValidSeed] at hv
    have h : lng i := (Finset.mem_filter.1 hv.1).2
    show Rweight P X lng i = (X.ord.entry i).weight
    simp only [Rweight, h, ↓reduceIte]

/-- The selected records split by the vanishing of the residual. -/
def splitSel : NZ P X lng ⊕ ZSeed P X lng ≃ SelT P X where
  toFun x := match x with
    | .inl i => ⟨i.1, i.2.1⟩
    | .inr z => ⟨z.1, z.2.1⟩
  invFun i := if h : R P X lng i.1 = 0 then .inr ⟨i.1, i.2, h⟩ else .inl ⟨i.1, i.2, h⟩
  left_inv x := by
    rcases x with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · simp [h2]
    · simp [h2]
  right_inv i := by
    by_cases h : R P X lng i.1 = 0
    · simp [h]
    · simp [h]

def rCongr : WordT (NSeed P X lng) (AccIx P X lng) (fun s => sBook P X lng s.1) (tbX P X lng) ≃
    WordT (NZ P X lng) (AccIx P X lng) (fun i => Weak.base X i.1) (tbX P X lng) :=
  WordT.congr (nseedEquiv P X lng) (Equiv.refl _) (fun s => nseed_base P X lng s) (fun _ => rfl)

def zsplit : WordT (NZ P X lng ⊕ ZSeed P X lng) (AccIx P X lng)
    (fun s => Weak.base X (splitSel P X lng s).1) (tbX P X lng) ≃ PWD P X lng :=
  WordT.congr (splitSel P X lng) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)

/-- **`R`-words and (ZN) words together are the words of the selected records.** -/
def rz : RWord P X lng ⊕ ZWord P X lng ≃ PWD P X lng :=
  ((Equiv.sumCongr ((rSub P X lng).trans (rCongr P X lng)) (Equiv.refl (ZWord P X lng))).trans
    (WordT.sumSeed (A := AccIx P X lng) (tb := tbX P X lng)
      (K := fun s => Weak.base X (splitSel P X lng s).1)).symm).trans (zsplit P X lng)

/-- The pending record of an `R`-word or of a (ZN) word, as in `pendWZ`. -/
def rzRec : RWord P X lng ⊕ ZWord P X lng → PRecord L X.part.n
  | .inl w => rwRec P X lng w
  | .inr z => zRec P X lng z

abbrev pg (v : PWD P X lng) : ℕ := WordT.grade (fun i => (X.ord.entry i.1).grade) (tgX P X lng) v
abbrev pa (v : PWD P X lng) : Fin L := (X.ord.entry v.2.1.1.1).anchor
abbrev pw (v : PWD P X lng) : ℝ := WordT.weight (fun i => Rweight P X lng i.1) (twX P X lng) v
abbrev pb (v : PWD P X lng) : Finset (Fin X.part.n) := WordT.book v

theorem rz_grade (x : RWord P X lng ⊕ ZWord P X lng) :
    (rzRec P X lng x).grade = pg P X lng (rz P X lng x) := by
  rcases x with w | z <;> rfl

theorem rz_anchor (x : RWord P X lng ⊕ ZWord P X lng) :
    (rzRec P X lng x).anchor = pa P X lng (rz P X lng x) := by
  rcases x with w | z <;> rfl

theorem rz_weight (x : RWord P X lng ⊕ ZWord P X lng) :
    (rzRec P X lng x).weight = pw P X lng (rz P X lng x) := by
  rcases x with ⟨⟨m, ⟨⟨s, ws⟩, hm, hr⟩⟩, hk⟩ | z
  · show (2 ^ m / m.factorial : ℝ) * sWeight P X lng s * _ =
      (2 ^ m / m.factorial : ℝ) * Rweight P X lng (nseedEquiv P X lng ⟨s, hk⟩).1 * _
    rw [nseed_weight P X lng ⟨s, hk⟩]
    rfl
  · rfl

theorem rz_book (x : RWord P X lng ⊕ ZWord P X lng) :
    (rzRec P X lng x).book = pb P X lng (rz P X lng x) := by
  rcases x with ⟨⟨m, ⟨⟨s, ws⟩, hm, hr⟩⟩, hk⟩ | z
  · show sBook P X lng s ∪ _ = Weak.base X (nseedEquiv P X lng ⟨s, hk⟩).1 ∪ _
    rw [nseed_base P X lng ⟨s, hk⟩]
    rfl
  · rfl

theorem rz_base (x : RWord P X lng ⊕ ZWord P X lng) :
    (rzRec P X lng x).base = pb P X lng (rz P X lng x) := by
  rcases x with ⟨⟨m, ⟨⟨s, ws⟩, hm, hr⟩⟩, hk⟩ | z
  · show sBook P X lng s ∪ _ = Weak.base X (nseedEquiv P X lng ⟨s, hk⟩).1 ∪ _
    rw [nseed_base P X lng ⟨s, hk⟩]
    rfl
  · rfl

end One

/-! ## Across two related states -/

section Cross
variable {Pt : Partition L} {P P' : Params} {W W' : GOver L Pt}
  {lng : W.gs.st.ord.idx → Prop} {lng' : W'.gs.st.ord.idx → Prop}

/-- **The words of the selected records, renamed** (no vanishing test on either side). -/
def pwdCongr (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng') :
    PWD P W.gs.st lng ≃ PWD P' W'.gs.st lng' :=
  WordT.congr (eSel e hm) (eAcc e hm hL) (fun i => base_eq e i.1) (fun x => eAcc_tBook e hm hL x)

section PWD
variable (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')

theorem pwd_grade (v : PWD P W.gs.st lng) :
    pg P' W'.gs.st lng' (pwdCongr e hm hL v) = pg P W.gs.st lng v :=
  WordT.grade_congr (eSel e hm) (eAcc e hm hL) (fun i => base_eq e i.1)
    (fun x => eAcc_tBook e hm hL x) (fun i => e.ogr i.1) (fun x => eAcc_tGrade e hm hL x) v

theorem pwd_anchor (v : PWD P W.gs.st lng) :
    pa P' W'.gs.st lng' (pwdCongr e hm hL v) = pa P W.gs.st lng v :=
  e.oan v.2.1.1.1

theorem pwd_weight (v : PWD P W.gs.st lng) :
    pw P' W'.gs.st lng' (pwdCongr e hm hL v) = pw P W.gs.st lng v :=
  WordT.weight_congr (eSel e hm) (eAcc e hm hL) (fun i => base_eq e i.1)
    (fun x => eAcc_tBook e hm hL x) (fun i => Rweight_eq e hm hL i.1 i.2)
    (fun x => eAcc_tWeight e hm hL x) v

theorem pwd_book (v : PWD P W.gs.st lng) :
    pb P' W'.gs.st lng' (pwdCongr e hm hL v) = pb P W.gs.st lng v :=
  WordT.book_congr (eSel e hm) (eAcc e hm hL) (fun i => base_eq e i.1)
    (fun x => eAcc_tBook e hm hL x) v

end PWD

/-- **The `R`-words and (ZN) words, renamed** through `PWD`: a word may change summand. -/
def eRZ (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng') :
    RWord P W.gs.st lng ⊕ ZWord P W.gs.st lng ≃ RWord P' W'.gs.st lng' ⊕ ZWord P' W'.gs.st lng' :=
  (rz P W.gs.st lng).trans ((pwdCongr e hm hL).trans (rz P' W'.gs.st lng').symm)

section RZ
variable (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')

theorem eRZ_rz (x : RWord P W.gs.st lng ⊕ ZWord P W.gs.st lng) :
    rz P' W'.gs.st lng' (eRZ e hm hL x) = pwdCongr e hm hL (rz P W.gs.st lng x) := by
  simp only [eRZ, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem eRZ_seed (x : RWord P W.gs.st lng ⊕ ZWord P W.gs.st lng) :
    (rz P' W'.gs.st lng' (eRZ e hm hL x)).2.1.1 = eSel e hm (rz P W.gs.st lng x).2.1.1 := by
  rw [eRZ_rz]
  rfl

theorem eRZ_grade (x : RWord P W.gs.st lng ⊕ ZWord P W.gs.st lng) :
    (rzRec P' W'.gs.st lng' (eRZ e hm hL x)).grade = (rzRec P W.gs.st lng x).grade := by
  rw [rz_grade, rz_grade, eRZ_rz, pwd_grade]

theorem eRZ_anchor (x : RWord P W.gs.st lng ⊕ ZWord P W.gs.st lng) :
    (rzRec P' W'.gs.st lng' (eRZ e hm hL x)).anchor = (rzRec P W.gs.st lng x).anchor := by
  rw [rz_anchor, rz_anchor, eRZ_rz, pwd_anchor]

theorem eRZ_weight (x : RWord P W.gs.st lng ⊕ ZWord P W.gs.st lng) :
    (rzRec P' W'.gs.st lng' (eRZ e hm hL x)).weight = (rzRec P W.gs.st lng x).weight := by
  rw [rz_weight, rz_weight, eRZ_rz, pwd_weight]

theorem eRZ_book (x : RWord P W.gs.st lng ⊕ ZWord P W.gs.st lng) :
    (rzRec P' W'.gs.st lng' (eRZ e hm hL x)).book = (rzRec P W.gs.st lng x).book := by
  rw [rz_book, rz_book, eRZ_rz, pwd_book]

theorem eRZ_base (x : RWord P W.gs.st lng ⊕ ZWord P W.gs.st lng) :
    (rzRec P' W'.gs.st lng' (eRZ e hm hL x)).base = (rzRec P W.gs.st lng x).base := by
  rw [rz_base, rz_base, eRZ_rz, pwd_book]

end RZ

/-- Validity of an ordinary seed is carried. -/
theorem ovalid_iff (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')
    (i : W.gs.st.ord.idx) (κ : Weak.SeedKind) (hk : PW.OrdKind κ = true) :
    ValidSeed P' W'.gs.st lng' (e.eo i, κ) ↔ ValidSeed P W.gs.st lng (i, κ) := by
  cases κ with
  | unsel => exact not_congr (sel_iff e hm i)
  | diag => exact short_iff e hm hL i
  | off => exact short_iff e hm hL i
  | res => exact absurd hk (by simp [PW.OrdKind])
  | long => exact absurd hk (by simp [PW.OrdKind])

/-- The ordinary seeds, renamed. -/
def eOSeed (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng') :
    OSeed P W.gs.st lng ≃ OSeed P' W'.gs.st lng' where
  toFun s := ⟨⟨(e.eo s.1.1.1, s.1.1.2), (ovalid_iff e hm hL s.1.1.1 s.1.1.2 s.2).2 s.1.2⟩, s.2⟩
  invFun s := ⟨⟨(e.eo.symm s.1.1.1, s.1.1.2),
    (ovalid_iff e hm hL (e.eo.symm s.1.1.1) s.1.1.2 s.2).1
      (by rw [Equiv.apply_symm_apply]; exact s.1.2)⟩, s.2⟩
  left_inv s := Subtype.ext (Subtype.ext (Prod.ext (e.eo.symm_apply_apply _) rfl))
  right_inv s := Subtype.ext (Subtype.ext (Prod.ext (e.eo.apply_symm_apply _) rfl))

section OW
variable (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')

theorem eOSeed_book (s : OSeed P W.gs.st lng) :
    sBook P' W'.gs.st lng' (eOSeed e hm hL s).1 = sBook P W.gs.st lng s.1 := by
  rcases s with ⟨⟨⟨i, κ⟩, hv⟩, hk⟩
  cases κ with
  | unsel => exact e.obk i
  | diag => exact e.obk i
  | off => exact e.obk i
  | res => exact absurd hk (by simp [PW.OrdKind])
  | long => exact absurd hk (by simp [PW.OrdKind])

theorem eOSeed_weight (s : OSeed P W.gs.st lng) :
    sWeight P' W'.gs.st lng' (eOSeed e hm hL s).1 = sWeight P W.gs.st lng s.1 := by
  rcases s with ⟨⟨⟨i, κ⟩, hv⟩, hk⟩
  cases κ with
  | unsel => exact e.owt i
  | diag => exact e.owt i
  | off => exact congrArg (2 * ·) (e.owt i)
  | res => exact absurd hk (by simp [PW.OrdKind])
  | long => exact absurd hk (by simp [PW.OrdKind])

/-- **The ordinary words, renamed.** -/
def eOW : OWord P W.gs.st lng ≃ OWord P' W'.gs.st lng' :=
  (oSub P W.gs.st lng).trans ((WordT.congr (eOSeed e hm hL) (eAcc e hm hL)
    (fun s => eOSeed_book e hm hL s) (fun x => eAcc_tBook e hm hL x)).trans
      (oSub P' W'.gs.st lng').symm)

theorem eOW_oSub (w : OWord P W.gs.st lng) :
    oSub P' W'.gs.st lng' (eOW e hm hL w) = WordT.congr (eOSeed e hm hL) (eAcc e hm hL)
      (fun s => eOSeed_book e hm hL s) (fun x => eAcc_tBook e hm hL x) (oSub P W.gs.st lng w) := by
  simp only [eOW, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem eOW_grade (w : OWord P W.gs.st lng) :
    wGrade P' W'.gs.st lng' (eOW e hm hL w).1 = wGrade P W.gs.st lng w.1 := by
  show WordT.grade (fun s : OSeed P' W'.gs.st lng' => (W'.gs.st.ord.entry s.1.1.1).grade)
      (tgX P' W'.gs.st lng') (oSub P' W'.gs.st lng' (eOW e hm hL w)) =
    WordT.grade (fun s : OSeed P W.gs.st lng => (W.gs.st.ord.entry s.1.1.1).grade)
      (tgX P W.gs.st lng) (oSub P W.gs.st lng w)
  rw [eOW_oSub]
  exact WordT.grade_congr _ _ _ _ (fun s => e.ogr s.1.1.1) (fun x => eAcc_tGrade e hm hL x) _

theorem eOW_anchor (w : OWord P W.gs.st lng) :
    (W'.gs.st.ord.entry (eOW e hm hL w).1.2.1.1.1.1).anchor =
      (W.gs.st.ord.entry w.1.2.1.1.1.1).anchor := by
  show (W'.gs.st.ord.entry (oSub P' W'.gs.st lng' (eOW e hm hL w)).2.1.1.1.1.1).anchor = _
  rw [eOW_oSub]
  exact e.oan _

theorem eOW_weight (w : OWord P W.gs.st lng) :
    wWeight P' W'.gs.st lng' (eOW e hm hL w).1 = wWeight P W.gs.st lng w.1 := by
  show WordT.weight (fun s : OSeed P' W'.gs.st lng' => sWeight P' W'.gs.st lng' s.1)
      (twX P' W'.gs.st lng') (oSub P' W'.gs.st lng' (eOW e hm hL w)) =
    WordT.weight (fun s : OSeed P W.gs.st lng => sWeight P W.gs.st lng s.1) (twX P W.gs.st lng)
      (oSub P W.gs.st lng w)
  rw [eOW_oSub]
  exact WordT.weight_congr _ _ _ _ (fun s => eOSeed_weight e hm hL s)
    (fun x => eAcc_tWeight e hm hL x) _

theorem eOW_book (w : OWord P W.gs.st lng) :
    wBook P' W'.gs.st lng' (eOW e hm hL w).1 = wBook P W.gs.st lng w.1 := by
  show WordT.book (oSub P' W'.gs.st lng' (eOW e hm hL w)) = WordT.book (oSub P W.gs.st lng w)
  rw [eOW_oSub]
  exact WordT.book_congr _ _ _ _ _

end OW

/-- **The words of the old pending records, renamed.** -/
def eQ (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng') :
    QWord P W.gs.st lng ≃ QWord P' W'.gs.st lng' :=
  WordT.congr (S := W.gs.st.pend.idx) (S' := W'.gs.st.pend.idx) (A := AccIx P W.gs.st lng)
    (A' := AccIx P' W'.gs.st lng') (K := fun q => (W.gs.st.pend.entry q).base)
    (K' := fun q => (W'.gs.st.pend.entry q).base) (tb := tbX P W.gs.st lng)
    (tb' := tbX P' W'.gs.st lng') e.ep (eAcc e hm hL) (fun q => e.pbs q)
    (fun x => eAcc_tBook e hm hL x)

section Q
variable (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')

theorem eQ_apply (w : QWord P W.gs.st lng) :
    eQ e hm hL w = WordT.congr (S := W.gs.st.pend.idx) (S' := W'.gs.st.pend.idx)
      (A := AccIx P W.gs.st lng) (A' := AccIx P' W'.gs.st lng')
      (K := fun q => (W.gs.st.pend.entry q).base) (K' := fun q => (W'.gs.st.pend.entry q).base)
      (tb := tbX P W.gs.st lng) (tb' := tbX P' W'.gs.st lng') e.ep (eAcc e hm hL)
      (fun q => e.pbs q) (fun x => eAcc_tBook e hm hL x) w := rfl

theorem eQ_grade (w : QWord P W.gs.st lng) :
    qGrade P' W'.gs.st lng' (eQ e hm hL w) = qGrade P W.gs.st lng w := by
  show WordT.grade (S := W'.gs.st.pend.idx) (A := AccIx P' W'.gs.st lng')
      (K := fun q => (W'.gs.st.pend.entry q).base) (tb := tbX P' W'.gs.st lng')
      (fun q => (W'.gs.st.pend.entry q).grade) (tgX P' W'.gs.st lng') (eQ e hm hL w) =
    WordT.grade (S := W.gs.st.pend.idx) (A := AccIx P W.gs.st lng)
      (K := fun q => (W.gs.st.pend.entry q).base) (tb := tbX P W.gs.st lng)
      (fun q => (W.gs.st.pend.entry q).grade) (tgX P W.gs.st lng) w
  rw [eQ_apply]
  exact WordT.grade_congr (S := W.gs.st.pend.idx) (S' := W'.gs.st.pend.idx)
    (A := AccIx P W.gs.st lng) (A' := AccIx P' W'.gs.st lng')
    (K := fun q => (W.gs.st.pend.entry q).base) (K' := fun q => (W'.gs.st.pend.entry q).base)
    (tb := tbX P W.gs.st lng) (tb' := tbX P' W'.gs.st lng') e.ep (eAcc e hm hL) (fun q => e.pbs q)
    (fun x => eAcc_tBook e hm hL x) (sg := fun q => (W.gs.st.pend.entry q).grade)
    (sg' := fun q => (W'.gs.st.pend.entry q).grade) (tg := tgX P W.gs.st lng)
    (tg' := tgX P' W'.gs.st lng') (fun q => e.pgr q) (fun x => eAcc_tGrade e hm hL x) w

theorem eQ_weight (w : QWord P W.gs.st lng) :
    qWeight P' W'.gs.st lng' (eQ e hm hL w) = qWeight P W.gs.st lng w := by
  show WordT.weight (S := W'.gs.st.pend.idx) (A := AccIx P' W'.gs.st lng')
      (K := fun q => (W'.gs.st.pend.entry q).base) (tb := tbX P' W'.gs.st lng')
      (fun q => (W'.gs.st.pend.entry q).weight) (twX P' W'.gs.st lng') (eQ e hm hL w) =
    WordT.weight (S := W.gs.st.pend.idx) (A := AccIx P W.gs.st lng)
      (K := fun q => (W.gs.st.pend.entry q).base) (tb := tbX P W.gs.st lng)
      (fun q => (W.gs.st.pend.entry q).weight) (twX P W.gs.st lng) w
  rw [eQ_apply]
  exact WordT.weight_congr (S := W.gs.st.pend.idx) (S' := W'.gs.st.pend.idx)
    (A := AccIx P W.gs.st lng) (A' := AccIx P' W'.gs.st lng')
    (K := fun q => (W.gs.st.pend.entry q).base) (K' := fun q => (W'.gs.st.pend.entry q).base)
    (tb := tbX P W.gs.st lng) (tb' := tbX P' W'.gs.st lng') e.ep (eAcc e hm hL) (fun q => e.pbs q)
    (fun x => eAcc_tBook e hm hL x) (sw := fun q => (W.gs.st.pend.entry q).weight)
    (sw' := fun q => (W'.gs.st.pend.entry q).weight) (tw := twX P W.gs.st lng)
    (tw' := twX P' W'.gs.st lng') (fun q => e.pwt q) (fun x => eAcc_tWeight e hm hL x) w

theorem eQ_ext (w : QWord P W.gs.st lng) :
    qExt P' W'.gs.st lng' (eQ e hm hL w) = qExt P W.gs.st lng w := by
  show WordT.book (S := W'.gs.st.pend.idx) (A := AccIx P' W'.gs.st lng')
      (K := fun q => (W'.gs.st.pend.entry q).base) (tb := tbX P' W'.gs.st lng') (eQ e hm hL w) =
    WordT.book (S := W.gs.st.pend.idx) (A := AccIx P W.gs.st lng)
      (K := fun q => (W.gs.st.pend.entry q).base) (tb := tbX P W.gs.st lng) w
  rw [eQ_apply]
  exact WordT.book_congr (S := W.gs.st.pend.idx) (S' := W'.gs.st.pend.idx)
    (A := AccIx P W.gs.st lng) (A' := AccIx P' W'.gs.st lng')
    (K := fun q => (W.gs.st.pend.entry q).base) (K' := fun q => (W'.gs.st.pend.entry q).base)
    (tb := tbX P W.gs.st lng) (tb' := tbX P' W'.gs.st lng') e.ep (eAcc e hm hL) (fun q => e.pbs q)
    (fun x => eAcc_tBook e hm hL x) w

theorem eQ_anchor (w : QWord P W.gs.st lng) :
    (W'.gs.st.pend.entry (eQ e hm hL w).2.1.1).anchor = (W.gs.st.pend.entry w.2.1.1).anchor :=
  e.pan w.2.1.1

end Q

end Cross

end I1JRZ
