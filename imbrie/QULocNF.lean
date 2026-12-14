import imbrie.FCPass
import imbrie.I1QWord
import imbrie.I1RLDefs
import imbrie.I1WPass
import imbrie.I1ZDefs

/-! # QULocNF · the names of the completed pass, in a form that does not mention the primitives

Round QA, worker QULoc (EXB's open item: locality of the gated split; log `QU_LOC_log.md`).

The completed pass `FC.cpassC P Y π lng` builds its index types from the primitives `π` only through
the vanishing test `R_g ≠ 0` of the `R`-words and the (ZN) words. Taken together (as `I1JRZ.rz` does for
`I1JPass.cpass`) they are the words of the selected records with no vanishing test. So every name of the
pass has a **normal form** in a type that does not mention `π`, with metadata that do not mention `π`:

* atoms: `Y.aIdx ⊕ short` (`AIdxN`); ordinary records: `unselected ⊕ OWordN` (`OIdxN`);
  pending records: `(old ⊕ (selected ⊕ QWordN)) ⊕ PWDN` (`PIdxN`); origins: `Y.oIdx ⊕ selected`;
* `atomE`, `ordE`, `pendE`, `geoE`: the equivalences of `cpassC P Y π lng`'s index types with these;
* `*_atomE`, `*_ordE`, `*_pendE`, `*_geoE`, `orig_pendE`: kind, booking, grade, anchor, weight, extent,
  origin data and the origin map of every name, read through its normal form; and the value of every name
  as a function `aOpN π`, `oOpN π`, `pOpN π` of its normal form and of `π`.

Every lemma here is about ONE primitive `π` (the kernel never has to compare two passes). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL PX PX.PW

namespace QULocNF

open I1WPass (Prim)
open I1QWord I1RLDefs I1ZDefs

variable {L : ℕ}

/-! ## 1. Normal forms (no primitive) -/

section NF
variable (P : Params) (X : State L) (lng : X.ord.idx → Prop)

/-- The short records (selected, not refused). -/
def shortN : Finset X.ord.idx := (Weak.sel P X).filter fun i => ¬ lng i

/-- The accepted shells of the short records. -/
def accSetN : Finset (X.ord.idx × ShellIx X.aIdx) :=
  (shortN P X lng).biUnion fun i => (Weak.acc P X i).image fun t => (i, t)

abbrev AccN : Type := {x // x ∈ accSetN P X lng}

abbrev tbN : AccN P X lng → Finset (Fin X.part.n) := fun x => Weak.tBook X x.1.1 x.1.2
abbrev tgN : AccN P X lng → ℕ := fun x => Weak.tGrade P X x.1.1 x.1.2
abbrev twN : AccN P X lng → ℝ := fun x => Weak.tWeight P X x.1.1 x.1.2

/-- Validity of a seed of an ordinary word (kinds `W`, `g^d`, `g^off`). -/
def OValid (s : X.ord.idx × Weak.SeedKind) : Prop :=
  match s.2 with
  | .unsel => s.1 ∉ Weak.sel P X
  | .diag => s.1 ∈ shortN P X lng
  | .off => s.1 ∈ shortN P X lng
  | .res => False
  | .long => False

abbrev OSeedN : Type := {s : X.ord.idx × Weak.SeedKind // OValid P X lng s}
abbrev SelN : Type := {i : X.ord.idx // i ∈ Weak.sel P X}

/-- Ordinary words. -/
abbrev OWordN : Type :=
  WordT (OSeedN P X lng) (AccN P X lng) (fun s => (X.ord.entry s.1.1).book) (tbN P X lng)
/-- Words of the selected records (the `R`-words and the (ZN) words together). -/
abbrev PWDN : Type := WordT (SelN P X) (AccN P X lng) (fun i => Weak.base X i.1) (tbN P X lng)
/-- Words of the old pending records. -/
abbrev QWordN : Type :=
  WordT X.pend.idx (AccN P X lng) (fun q => (X.pend.entry q).base) (tbN P X lng)

abbrev AIdxN : Type := X.aIdx ⊕ {i // i ∈ shortN P X lng}
abbrev OIdxN : Type := {i // i ∉ Weak.sel P X} ⊕ OWordN P X lng
abbrev PIdxN : Type := (X.pend.idx ⊕ (SelN P X ⊕ QWordN P X lng)) ⊕ PWDN P X lng

/-- The weight of a residual (W8 / W4′). -/
def RwN (i : X.ord.idx) : ℝ :=
  if lng i then (X.ord.entry i).weight
  else P.Cres * (1 + (X.ord.entry i).grade) ^ 5 * (X.ord.entry i).weight

/-- The weight of an ordinary seed. -/
def oswN (s : OSeedN P X lng) : ℝ :=
  match s.1.2 with
  | .off => 2 * (X.ord.entry s.1.1).weight
  | _ => (X.ord.entry s.1.1).weight

/-! ### Metadata of the normal names -/

def aKindN : AIdxN P X lng → AtomKind L
  | .inl j => eraseρ (X.atom j).kind
  | .inr i => eraseρ (.pos (X.ord.entry i.1).grade (X.ord.entry i.1).anchor (X.ord.entry i.1).weight
      (X.part.phys (X.ord.entry i.1).book))

def aBookN : AIdxN P X lng → Finset (Fin X.part.n)
  | .inl j => (X.atom j).book
  | .inr i => (X.ord.entry i.1).book

def oGradeN : OIdxN P X lng → ℕ
  | .inl i => (X.ord.entry i.1).grade
  | .inr v => WordT.grade (fun s => (X.ord.entry s.1.1).grade) (tgN P X lng) v

def oAnchorN : OIdxN P X lng → Fin L
  | .inl i => (X.ord.entry i.1).anchor
  | .inr v => (X.ord.entry v.2.1.1.1.1).anchor

def oWeightN : OIdxN P X lng → ℝ
  | .inl i => (X.ord.entry i.1).weight
  | .inr v => WordT.weight (oswN P X lng) (twN P X lng) v

def oBookN : OIdxN P X lng → Finset (Fin X.part.n)
  | .inl i => (X.ord.entry i.1).book
  | .inr v => WordT.book v

def pGradeN : PIdxN P X lng → ℕ
  | .inl (.inl q) => (X.pend.entry q).grade
  | .inl (.inr (.inl i)) => (X.ord.entry i.1).grade
  | .inl (.inr (.inr w)) => WordT.grade (fun q => (X.pend.entry q).grade) (tgN P X lng) w
  | .inr v => WordT.grade (fun i => (X.ord.entry i.1).grade) (tgN P X lng) v

def pAnchorN : PIdxN P X lng → Fin L
  | .inl (.inl q) => (X.pend.entry q).anchor
  | .inl (.inr (.inl i)) => (X.ord.entry i.1).anchor
  | .inl (.inr (.inr w)) => (X.pend.entry w.2.1.1).anchor
  | .inr v => (X.ord.entry v.2.1.1.1).anchor

def pWeightN : PIdxN P X lng → ℝ
  | .inl (.inl q) => (X.pend.entry q).weight
  | .inl (.inr (.inl i)) => RwN P X lng i.1
  | .inl (.inr (.inr w)) => WordT.weight (fun q => (X.pend.entry q).weight) (twN P X lng) w
  | .inr v => WordT.weight (fun i => RwN P X lng i.1) (twN P X lng) v

def pBookN : PIdxN P X lng → Finset (Fin X.part.n)
  | .inl (.inl q) => (X.pend.entry q).book
  | .inl (.inr (.inl i)) => (X.ord.entry i.1).book
  | .inl (.inr (.inr w)) => WordT.book w
  | .inr v => WordT.book v

def pBaseN : PIdxN P X lng → Finset (Fin X.part.n)
  | .inl (.inl q) => (X.pend.entry q).base
  | .inl (.inr (.inl i)) => Weak.base X i.1
  | .inl (.inr (.inr w)) => WordT.book w
  | .inr v => WordT.book v

/-! ### Values of the normal names, as functions of the primitives -/

/-- Nested commutators with the capped shells of `π`. -/
def nestN (π : Prim X) (F₀ : Op L) {m : ℕ} (ws : Fin m → AccN P X lng) : Op L :=
  (List.ofFn ws).foldl (fun Y t => PX.comm (I1WPass.Ahat P X π t.1.1 t.1.2) Y) F₀

/-- The residual `R_g` (W8 / W4′) of `π`. -/
def RN (π : Prim X) (i : X.ord.idx) : Op L :=
  if lng i then (X.ord.entry i).op else I1WPass.goff X π i + PX.comm (I1WPass.Aghat P X π i) X.D

def aOpN (π : Prim X) : AIdxN P X lng → Op L
  | .inl j => (X.atom j).op
  | .inr i => π.gd i.1

def osOpN (π : Prim X) (s : OSeedN P X lng) : Op L :=
  match s.1.2 with
  | .unsel => (X.ord.entry s.1.1).op
  | .diag => π.gd s.1.1
  | .off => I1WPass.goff X π s.1.1
  | .res => 0
  | .long => 0

def ocoefN (s : OSeedN P X lng) (m : ℕ) : ℝ :=
  match s.1.2 with
  | .off => m / (m + 1).factorial
  | .res => 1 / (m + 1).factorial
  | _ => 1 / m.factorial

def oOpN (π : Prim X) : OIdxN P X lng → Op L
  | .inl i => (X.ord.entry i.1).op
  | .inr v => ((ocoefN P X lng v.2.1.1 v.1 : ℝ) : ℂ) • nestN P X lng π (osOpN P X lng π v.2.1.1) v.2.1.2

def pOpN (π : Prim X) : PIdxN P X lng → Op L
  | .inl (.inl q) => (X.pend.entry q).op
  | .inl (.inr (.inl i)) => RN P X lng π i.1
  | .inl (.inr (.inr w)) =>
      (((1 : ℝ) / w.1.factorial : ℝ) : ℂ) • nestN P X lng π (X.pend.entry w.2.1.1).op w.2.1.2
  | .inr v => ((if lng v.2.1.1.1 then (1 : ℝ) / v.1.factorial else 1 / (v.1 + 1).factorial : ℝ) : ℂ) •
      nestN P X lng π (RN P X lng π v.2.1.1.1) v.2.1.2

end NF

/-! ### Origins (they never read the primitives) -/

section NG
variable (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop)

abbrev GIdxN : Type := Y.geo.oIdx ⊕ SelN P Y.st

def gIN : GIdxN P Y → Finset (Fin L)
  | .inl o => (Y.geo.origin o).I
  | .inr i => Y.st.part.phys (Weak.base Y.st i.1)

def gNN : GIdxN P Y → ℕ
  | .inl o => (Y.geo.origin o).n
  | .inr i => (Y.st.ord.entry i.1).grade

def gLiveN : GIdxN P Y → Bool
  | .inl o => Y.geo.live o
  | .inr _ => true

/-- The origin of a pending record, in normal form. -/
def pOrigN : PIdxN P Y.st lng → GIdxN P Y
  | .inl (.inl q) => .inl (Y.orig q)
  | .inl (.inr (.inl i)) => .inr i
  | .inl (.inr (.inr w)) => .inl (Y.orig w.2.1.1)
  | .inr v => .inr v.2.1.1

def aSuppN (n : AIdxN P Y.st lng) : Finset (Fin L) :=
  Y.st.part.phys (aBookN P Y.st lng n) ∪ kindSupp (aKindN P Y.st lng n)

def oSuppN (n : OIdxN P Y.st lng) : Finset (Fin L) :=
  insert (oAnchorN P Y.st lng n) (Y.st.part.phys (oBookN P Y.st lng n))

def pSuppN (n : PIdxN P Y.st lng) : Finset (Fin L) :=
  insert (pAnchorN P Y.st lng n) (Y.st.part.phys (pBookN P Y.st lng n) ∪
    Y.st.part.phys (pBaseN P Y.st lng n) ∪ gIN P Y (pOrigN P Y lng n))

end NG

/-! ## 2. The names of one pass, in normal form -/

section Pi
variable (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop) (π : Prim Y.st)

abbrev tbX : PX.FC.AccIx P Y.st π lng → Finset (Fin Y.st.part.n) := fun x => Weak.tBook Y.st x.1.1 x.1.2

def accE : PX.FC.AccIx P Y.st π lng ≃ AccN P Y.st lng where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Atoms -/

def shortE : {i // i ∈ PX.FC.short P Y.st π lng} ≃ {i // i ∈ shortN P Y.st lng} where
  toFun i := ⟨i.1, i.2⟩
  invFun i := ⟨i.1, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def atomE : (PX.FC.cpassC P Y π lng).st.aIdx ≃ AIdxN P Y.st lng :=
  Equiv.sumCongr (Equiv.refl Y.st.aIdx) (shortE P Y lng π)

theorem kind_atomE (x : (PX.FC.cpassC P Y π lng).st.aIdx) :
    eraseρ ((PX.FC.cpassC P Y π lng).st.atom x).kind = aKindN P Y.st lng (atomE P Y lng π x) := by
  rcases x with j | i <;> rfl

theorem book_atomE (x : (PX.FC.cpassC P Y π lng).st.aIdx) :
    (PX.FC.cpassC P Y π lng).st.part.phys ((PX.FC.cpassC P Y π lng).st.atom x).book =
      Y.st.part.phys (aBookN P Y.st lng (atomE P Y lng π x)) := by
  rcases x with j | i <;> rfl

theorem aSupp_atomE (x : (PX.FC.cpassC P Y π lng).st.aIdx) :
    aSupp (PX.FC.cpassC P Y π lng) x = aSuppN P Y lng (atomE P Y lng π x) := by
  unfold aSupp aSuppN
  rw [book_atomE, ← kindSupp_eraseρ, kind_atomE]

theorem op_atomE (x : (PX.FC.cpassC P Y π lng).st.aIdx) :
    ((PX.FC.cpassC P Y π lng).st.atom x).op = aOpN P Y.st lng π (atomE P Y lng π x) := by
  rcases x with j | i <;> rfl


/-! ### Ordinary records -/

theorem oValid_of {s : Y.st.ord.idx × Weak.SeedKind} (hv : PX.FC.ValidSeed P Y.st π lng s)
    (hk : OrdKind s.2 = true) : OValid P Y.st lng s := by
  obtain ⟨i, κ⟩ := s
  cases κ
  · exact hv
  · exact hv
  · exact hv
  · exact absurd hk Bool.false_ne_true
  · exact absurd hk Bool.false_ne_true

theorem validSeed_of {s : Y.st.ord.idx × Weak.SeedKind} (hv : OValid P Y.st lng s) :
    PX.FC.ValidSeed P Y.st π lng s := by
  obtain ⟨i, κ⟩ := s
  cases κ
  · exact hv
  · exact hv
  · exact hv
  · exact hv.elim
  · exact hv.elim

theorem ordKind_of {s : Y.st.ord.idx × Weak.SeedKind} (hv : OValid P Y.st lng s) :
    OrdKind s.2 = true := by
  obtain ⟨i, κ⟩ := s
  cases κ
  · rfl
  · rfl
  · rfl
  · exact hv.elim
  · exact hv.elim

/-- The ordinary seeds of `π` are the primitive-free ordinary seeds. -/
def oseedE : {s : PX.FC.Seed P Y.st π lng // OrdKind s.1.2 = true} ≃ OSeedN P Y.st lng where
  toFun s := ⟨s.1.1, oValid_of P Y lng π s.1.2 s.2⟩
  invFun s := ⟨⟨s.1, validSeed_of P Y lng π s.2⟩, ordKind_of P Y lng s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sBook_oseedE (s : {s : PX.FC.Seed P Y.st π lng // OrdKind s.1.2 = true}) :
    (Y.st.ord.entry (oseedE P Y lng π s).1.1).book = PX.FC.sBook P Y.st π lng s.1 := by
  rcases s with ⟨⟨⟨i, κ⟩, hv⟩, hk⟩
  cases κ
  · rfl
  · rfl
  · rfl
  · exact absurd hk Bool.false_ne_true
  · exact absurd hk Bool.false_ne_true

/-- **The ordinary words of `π`, in normal form.** -/
def owE : PX.FC.OWord P Y.st π lng ≃ OWordN P Y.st lng :=
  (WordT.subSeed (S := PX.FC.Seed P Y.st π lng) (A := PX.FC.AccIx P Y.st π lng)
    (K := PX.FC.sBook P Y.st π lng) (tb := tbX P Y lng π) (fun s => OrdKind s.1.2 = true)).trans
    (WordT.congr (oseedE P Y lng π) (accE P Y lng π) (sBook_oseedE P Y lng π) (fun _ => rfl))

def ordE : (PX.FC.cpassC P Y π lng).st.ord.idx ≃ OIdxN P Y.st lng :=
  Equiv.sumCongr (Equiv.refl _) (owE P Y lng π)

theorem grade_ordE (x : (PX.FC.cpassC P Y π lng).st.ord.idx) :
    ((PX.FC.cpassC P Y π lng).st.ord.entry x).grade = oGradeN P Y.st lng (ordE P Y lng π x) := by
  rcases x with i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩
  · rfl
  · rfl

theorem anchor_ordE (x : (PX.FC.cpassC P Y π lng).st.ord.idx) :
    ((PX.FC.cpassC P Y π lng).st.ord.entry x).anchor = oAnchorN P Y.st lng (ordE P Y lng π x) := by
  rcases x with i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩
  · rfl
  · rfl

theorem weight_ordE (x : (PX.FC.cpassC P Y π lng).st.ord.idx) :
    ((PX.FC.cpassC P Y π lng).st.ord.entry x).weight = oWeightN P Y.st lng (ordE P Y lng π x) := by
  rcases x with i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩
  · rfl
  · cases κ
    · rfl
    · rfl
    · rfl
    · exact absurd hk Bool.false_ne_true
    · exact absurd hk Bool.false_ne_true

theorem book_ordE (x : (PX.FC.cpassC P Y π lng).st.ord.idx) :
    (PX.FC.cpassC P Y π lng).st.part.phys ((PX.FC.cpassC P Y π lng).st.ord.entry x).book =
      Y.st.part.phys (oBookN P Y.st lng (ordE P Y lng π x)) := by
  rcases x with i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩
  · rfl
  · cases κ
    · rfl
    · rfl
    · rfl
    · exact absurd hk Bool.false_ne_true
    · exact absurd hk Bool.false_ne_true

theorem oSupp_ordE (x : (PX.FC.cpassC P Y π lng).st.ord.idx) :
    oSupp (PX.FC.cpassC P Y π lng) x = oSuppN P Y lng (ordE P Y lng π x) := by
  unfold oSupp oSuppN
  rw [book_ordE, anchor_ordE]

theorem nest_accE (F₀ : Op L) {m : ℕ} (ws : Fin m → PX.FC.AccIx P Y.st π lng) :
    PX.FC.nest P Y.st π lng F₀ ws = nestN P Y.st lng π F₀ (fun k => accE P Y lng π (ws k)) := by
  unfold PX.FC.nest nestN
  show _ = (List.ofFn (accE P Y lng π ∘ ws)).foldl _ F₀
  rw [← List.map_ofFn, List.foldl_map]
  rfl

theorem op_ordE (x : (PX.FC.cpassC P Y π lng).st.ord.idx) :
    ((PX.FC.cpassC P Y π lng).st.ord.entry x).op = oOpN P Y.st lng π (ordE P Y lng π x) := by
  rcases x with i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩
  · rfl
  · have e1 : ((PX.FC.cpassC P Y π lng).st.ord.entry (.inr ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩)).op =
        ((PX.FC.coef P Y.st π lng ⟨(i, κ), hv⟩ m : ℝ) : ℂ) •
          PX.FC.nest P Y.st π lng (PX.FC.sOp P Y.st π lng ⟨(i, κ), hv⟩) ws := rfl
    have e2 : oOpN P Y.st lng π (ordE P Y lng π (.inr ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩)) =
        ((ocoefN P Y.st lng ⟨(i, κ), oValid_of P Y lng π hv hk⟩ m : ℝ) : ℂ) •
          nestN P Y.st lng π (osOpN P Y.st lng π ⟨(i, κ), oValid_of P Y lng π hv hk⟩)
            (fun k => accE P Y lng π (ws k)) := rfl
    rw [e1, e2, nest_accE]
    cases κ
    · rfl
    · rfl
    · rfl
    · exact absurd hk Bool.false_ne_true
    · exact absurd hk Bool.false_ne_true


/-! ### Pending records: the `R`-words and the (ZN) words together (port of `I1JRZ.rz`) -/

abbrev NSeedC : Type := {s : PX.FC.Seed P Y.st π lng // ¬ OrdKind s.1.2 = true}
abbrev NZC : Type := {i : Y.st.ord.idx // i ∈ Weak.sel P Y.st ∧ PX.FC.R P Y.st π lng i ≠ 0}

theorem nseed_mem (s : NSeedC P Y lng π) :
    s.1.1.1 ∈ Weak.sel P Y.st ∧ PX.FC.R P Y.st π lng s.1.1.1 ≠ 0 := by
  rcases s with ⟨⟨⟨i, κ⟩, hv⟩, hk⟩
  cases κ with
  | unsel => exact absurd rfl hk
  | diag => exact absurd rfl hk
  | off => exact absurd rfl hk
  | res =>
    simp only [PX.FC.ValidSeed] at hv
    exact Finset.mem_filter.1 hv.2
  | long =>
    simp only [PX.FC.ValidSeed] at hv
    exact Finset.mem_filter.1 hv.2

/-- **A pending seed is its selected record** (the kind is `long` iff the record is refused). -/
def nseedE : NSeedC P Y lng π ≃ NZC P Y lng π where
  toFun s := ⟨s.1.1.1, nseed_mem P Y lng π s⟩
  invFun i := ⟨⟨(i.1, if lng i.1 then .long else .res), by
      by_cases h : lng i.1
      · simp only [h, ↓reduceIte, PX.FC.ValidSeed]
        exact ⟨Finset.mem_filter.2 ⟨i.2.1, h⟩, Finset.mem_filter.2 i.2⟩
      · simp only [h, ↓reduceIte, PX.FC.ValidSeed]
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
      simp only [PX.FC.ValidSeed] at hv
      have h : ¬ lng i := (Finset.mem_filter.1 hv.1).2
      simp only [h, ↓reduceIte]
    | long =>
      simp only [PX.FC.ValidSeed] at hv
      have h : lng i := (Finset.mem_filter.1 hv.1).2
      simp only [h, ↓reduceIte]
  right_inv _ := rfl

theorem nseed_base (s : NSeedC P Y lng π) :
    Weak.base Y.st (nseedE P Y lng π s).1 = PX.FC.sBook P Y.st π lng s.1 := by
  rcases s with ⟨⟨⟨i, κ⟩, hv⟩, hk⟩
  cases κ with
  | unsel => exact absurd rfl hk
  | diag => exact absurd rfl hk
  | off => exact absurd rfl hk
  | res => rfl
  | long => rfl

/-- The selected records split by the vanishing of the residual. -/
def splitSelC : NZC P Y lng π ⊕ PX.FC.ZSeed P Y.st π lng ≃ SelN P Y.st where
  toFun x := match x with
    | .inl i => ⟨i.1, i.2.1⟩
    | .inr z => ⟨z.1, z.2.1⟩
  invFun i := if h : PX.FC.R P Y.st π lng i.1 = 0 then .inr ⟨i.1, i.2, h⟩ else .inl ⟨i.1, i.2, h⟩
  left_inv x := by
    rcases x with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · simp [h2]
    · simp [h2]
  right_inv i := by
    by_cases h : PX.FC.R P Y.st π lng i.1 = 0
    · simp [h]
    · simp [h]

def rSubC : PX.FC.RWord P Y.st π lng ≃
    WordT (NSeedC P Y lng π) (PX.FC.AccIx P Y.st π lng) (fun s => PX.FC.sBook P Y.st π lng s.1)
      (tbX P Y lng π) :=
  WordT.subSeed (S := PX.FC.Seed P Y.st π lng) (A := PX.FC.AccIx P Y.st π lng)
    (K := PX.FC.sBook P Y.st π lng) (tb := tbX P Y lng π) (fun s => ¬ OrdKind s.1.2 = true)

def rCongrC : WordT (NSeedC P Y lng π) (PX.FC.AccIx P Y.st π lng)
      (fun s => PX.FC.sBook P Y.st π lng s.1) (tbX P Y lng π) ≃
    WordT (NZC P Y lng π) (PX.FC.AccIx P Y.st π lng) (fun i => Weak.base Y.st i.1) (tbX P Y lng π) :=
  WordT.congr (nseedE P Y lng π) (Equiv.refl _) (fun s => nseed_base P Y lng π s) (fun _ => rfl)

def zsplitC : WordT (NZC P Y lng π ⊕ PX.FC.ZSeed P Y.st π lng) (PX.FC.AccIx P Y.st π lng)
      (fun s => Weak.base Y.st (splitSelC P Y lng π s).1) (tbX P Y lng π) ≃
    WordT (SelN P Y.st) (PX.FC.AccIx P Y.st π lng) (fun i => Weak.base Y.st i.1) (tbX P Y lng π) :=
  WordT.congr (splitSelC P Y lng π) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)

/-- **`R`-words and (ZN) words together are the words of the selected records.** -/
def rzC : PX.FC.RWord P Y.st π lng ⊕ PX.FC.ZWord P Y.st π lng ≃
    WordT (SelN P Y.st) (PX.FC.AccIx P Y.st π lng) (fun i => Weak.base Y.st i.1) (tbX P Y lng π) :=
  ((Equiv.sumCongr ((rSubC P Y lng π).trans (rCongrC P Y lng π))
      (Equiv.refl (PX.FC.ZWord P Y.st π lng))).trans
    (WordT.sumSeed (A := PX.FC.AccIx P Y.st π lng) (tb := tbX P Y lng π)
      (K := fun s => Weak.base Y.st (splitSelC P Y lng π s).1)).symm).trans (zsplitC P Y lng π)

def pwdE : WordT (SelN P Y.st) (PX.FC.AccIx P Y.st π lng) (fun i => Weak.base Y.st i.1)
      (tbX P Y lng π) ≃ PWDN P Y.st lng :=
  WordT.congr (Equiv.refl _) (accE P Y lng π) (fun _ => rfl) (fun _ => rfl)

def qwE : PX.FC.QWord P Y.st π lng ≃ QWordN P Y.st lng :=
  WordT.congr (S := Y.st.pend.idx) (A := PX.FC.AccIx P Y.st π lng)
    (K := fun q => (Y.st.pend.entry q).base) (tb := tbX P Y lng π) (Equiv.refl _) (accE P Y lng π)
    (fun _ => rfl) (fun _ => rfl)

end Pi

/-- Regrouping of the pending names. -/
def shuffle {A B C D E : Type} : ((A ⊕ (B ⊕ (C ⊕ D))) ⊕ E) ≃ ((A ⊕ (B ⊕ D)) ⊕ (C ⊕ E)) where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr (.inl b)) => .inl (.inr (.inl b))
    | .inl (.inr (.inr (.inl c))) => .inr (.inl c)
    | .inl (.inr (.inr (.inr d))) => .inl (.inr (.inr d))
    | .inr e => .inr (.inr e)
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr (.inl b)) => .inl (.inr (.inl b))
    | .inl (.inr (.inr d)) => .inl (.inr (.inr (.inr d)))
    | .inr (.inl c) => .inl (.inr (.inr (.inl c)))
    | .inr (.inr e) => .inr e
  left_inv x := by rcases x with ((a | b | c | d) | e) <;> rfl
  right_inv x := by rcases x with ((a | b | d) | c | e) <;> rfl

section Pi2
variable (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop) (π : Prim Y.st)

/-- **The pending records of `π`, in normal form.** -/
def pendE : (PX.FC.cpassC P Y π lng).st.pend.idx ≃ PIdxN P Y.st lng :=
  (shuffle (A := Y.st.pend.idx) (B := SelN P Y.st) (C := PX.FC.RWord P Y.st π lng)
      (D := PX.FC.QWord P Y.st π lng) (E := PX.FC.ZWord P Y.st π lng)).trans
    (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (qwE P Y lng π)))
      ((rzC P Y lng π).trans (pwdE P Y lng π)))

/-- The origins (the same index type for every `π`). -/
def geoE : (PX.FC.cpassC P Y π lng).geo.oIdx ≃ GIdxN P Y := Equiv.refl _


theorem grade_pendE (x : (PX.FC.cpassC P Y π lng).st.pend.idx) :
    ((PX.FC.cpassC P Y π lng).st.pend.entry x).grade = pGradeN P Y.st lng (pendE P Y lng π x) := by
  rcases x with ((q | i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩ | ⟨m, ⟨⟨q, ws⟩, hm, hr⟩⟩) |
    ⟨m, ⟨⟨⟨i, hi⟩, ws⟩, hm, hr⟩⟩) <;> rfl

theorem anchor_pendE (x : (PX.FC.cpassC P Y π lng).st.pend.idx) :
    ((PX.FC.cpassC P Y π lng).st.pend.entry x).anchor = pAnchorN P Y.st lng (pendE P Y lng π x) := by
  rcases x with ((q | i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩ | ⟨m, ⟨⟨q, ws⟩, hm, hr⟩⟩) |
    ⟨m, ⟨⟨⟨i, hi⟩, ws⟩, hm, hr⟩⟩) <;> rfl

theorem long_of_valid {i : Y.st.ord.idx} (hv : PX.FC.ValidSeed P Y.st π lng (i, .long)) : lng i := by
  simp only [PX.FC.ValidSeed] at hv
  exact (Finset.mem_filter.1 hv.1).2

theorem short_of_valid {i : Y.st.ord.idx} (hv : PX.FC.ValidSeed P Y.st π lng (i, .res)) : ¬ lng i := by
  simp only [PX.FC.ValidSeed] at hv
  exact (Finset.mem_filter.1 hv.1).2

theorem weight_pendE (x : (PX.FC.cpassC P Y π lng).st.pend.idx) :
    ((PX.FC.cpassC P Y π lng).st.pend.entry x).weight = pWeightN P Y.st lng (pendE P Y lng π x) := by
  rcases x with ((q | i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩ | ⟨m, ⟨⟨q, ws⟩, hm, hr⟩⟩) |
    ⟨m, ⟨⟨⟨i, hi⟩, ws⟩, hm, hr⟩⟩)
  · rfl
  · rfl
  · cases κ with
    | unsel => exact absurd rfl hk
    | diag => exact absurd rfl hk
    | off => exact absurd rfl hk
    | res => rfl
    | long =>
      have h : lng i := long_of_valid P Y lng π hv
      have e : RwN P Y.st lng i = (Y.st.ord.entry i).weight := by simp [RwN, h]
      show _ * (Y.st.ord.entry i).weight * _ = _ * RwN P Y.st lng i * _
      rw [e]
      rfl
  · rfl
  · rfl

theorem book_pendE (x : (PX.FC.cpassC P Y π lng).st.pend.idx) :
    (PX.FC.cpassC P Y π lng).st.part.phys ((PX.FC.cpassC P Y π lng).st.pend.entry x).book =
      Y.st.part.phys (pBookN P Y.st lng (pendE P Y lng π x)) := by
  rcases x with ((q | i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩ | ⟨m, ⟨⟨q, ws⟩, hm, hr⟩⟩) |
    ⟨m, ⟨⟨⟨i, hi⟩, ws⟩, hm, hr⟩⟩)
  · rfl
  · rfl
  · cases κ with
    | unsel => exact absurd rfl hk
    | diag => exact absurd rfl hk
    | off => exact absurd rfl hk
    | res => rfl
    | long => rfl
  · rfl
  · rfl

theorem base_pendE (x : (PX.FC.cpassC P Y π lng).st.pend.idx) :
    (PX.FC.cpassC P Y π lng).st.part.phys ((PX.FC.cpassC P Y π lng).st.pend.entry x).base =
      Y.st.part.phys (pBaseN P Y.st lng (pendE P Y lng π x)) := by
  rcases x with ((q | i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩ | ⟨m, ⟨⟨q, ws⟩, hm, hr⟩⟩) |
    ⟨m, ⟨⟨⟨i, hi⟩, ws⟩, hm, hr⟩⟩)
  · rfl
  · rfl
  · cases κ with
    | unsel => exact absurd rfl hk
    | diag => exact absurd rfl hk
    | off => exact absurd rfl hk
    | res => rfl
    | long => rfl
  · rfl
  · rfl

theorem op_pendE (x : (PX.FC.cpassC P Y π lng).st.pend.idx) :
    ((PX.FC.cpassC P Y π lng).st.pend.entry x).op = pOpN P Y.st lng π (pendE P Y lng π x) := by
  rcases x with ((q | i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩ | ⟨m, ⟨⟨q, ws⟩, hm, hr⟩⟩) |
    ⟨m, ⟨⟨⟨i, hi⟩, ws⟩, hm, hr⟩⟩)
  · rfl
  · rfl
  · show ((PX.FC.coef P Y.st π lng ⟨(i, κ), hv⟩ m : ℝ) : ℂ) •
        PX.FC.nest P Y.st π lng (PX.FC.sOp P Y.st π lng ⟨(i, κ), hv⟩) ws = _
    rw [nest_accE]
    cases κ with
    | unsel => exact absurd rfl hk
    | diag => exact absurd rfl hk
    | off => exact absurd rfl hk
    | res =>
      have h : ¬ lng i := short_of_valid P Y lng π hv
      show _ = ((if lng i then (1 : ℝ) / m.factorial else 1 / (m + 1).factorial : ℝ) : ℂ) •
        nestN P Y.st lng π (RN P Y.st lng π i) (fun k => accE P Y lng π (ws k))
      simp only [h, ↓reduceIte]
      rfl
    | long =>
      have h : lng i := long_of_valid P Y lng π hv
      have e : RN P Y.st lng π i = (Y.st.ord.entry i).op := by simp [RN, h]
      show _ = ((if lng i then (1 : ℝ) / m.factorial else 1 / (m + 1).factorial : ℝ) : ℂ) •
        nestN P Y.st lng π (RN P Y.st lng π i) (fun k => accE P Y lng π (ws k))
      simp only [h, ↓reduceIte, e]
      rfl
  · show ((((1 : ℝ) / m.factorial : ℝ) : ℂ)) •
        PX.FC.nest P Y.st π lng (Y.st.pend.entry q).op ws = _
    rw [nest_accE]
    rfl
  · show ((PX.FC.zCoef P Y.st π lng ⟨m, ⟨⟨⟨i, hi⟩, ws⟩, hm, hr⟩⟩ : ℝ) : ℂ) •
        PX.FC.nest P Y.st π lng (PX.FC.R P Y.st π lng i) ws = _
    rw [nest_accE]
    rfl

/-! ### Origins and the origin map -/

theorem I_geoE (o : (PX.FC.cpassC P Y π lng).geo.oIdx) :
    ((PX.FC.cpassC P Y π lng).geo.origin o).I = gIN P Y (geoE P Y lng π o) := by
  rcases o with o | i <;> rfl

theorem n_geoE (o : (PX.FC.cpassC P Y π lng).geo.oIdx) :
    ((PX.FC.cpassC P Y π lng).geo.origin o).n = gNN P Y (geoE P Y lng π o) := by
  rcases o with o | i <;> rfl

theorem live_geoE (o : (PX.FC.cpassC P Y π lng).geo.oIdx) :
    (PX.FC.cpassC P Y π lng).geo.live o = gLiveN P Y (geoE P Y lng π o) := by
  rcases o with o | i <;> rfl

theorem orig_pendE (x : (PX.FC.cpassC P Y π lng).st.pend.idx) :
    geoE P Y lng π ((PX.FC.cpassC P Y π lng).orig x) = pOrigN P Y lng (pendE P Y lng π x) := by
  rcases x with ((q | i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩ | ⟨m, ⟨⟨q, ws⟩, hm, hr⟩⟩) |
    ⟨m, ⟨⟨⟨i, hi⟩, ws⟩, hm, hr⟩⟩) <;> rfl

theorem oriI_pendE (x : (PX.FC.cpassC P Y π lng).st.pend.idx) :
    ((PX.FC.cpassC P Y π lng).ori x).I = gIN P Y (pOrigN P Y lng (pendE P Y lng π x)) := by
  show ((PX.FC.cpassC P Y π lng).geo.origin ((PX.FC.cpassC P Y π lng).orig x)).I = _
  rw [I_geoE, orig_pendE]

theorem pSupp_pendE (x : (PX.FC.cpassC P Y π lng).st.pend.idx) :
    pSupp (PX.FC.cpassC P Y π lng) x = pSuppN P Y lng (pendE P Y lng π x) := by
  unfold pSupp pSuppN
  rw [anchor_pendE, book_pendE, base_pendE, oriI_pendE]

/-! ### The clock, the cells, the plus label -/

theorem k_eq : (PX.FC.cpassC P Y π lng).st.k = Y.st.k := rfl

theorem plus_eq (i : Fin L) : (PX.FC.cpassC P Y π lng).st.plus i = Y.st.plus i := rfl

theorem cells_eq (K : Finset (Fin L)) :
    CellsAgree K (PX.FC.cpassC P Y π lng).st.part (PX.FC.cpassC P Y π lng).st.isPart
      Y.st.part Y.st.isPart :=
  fun _ _ _ => Iff.rfl

end Pi2

end QULocNF
