import imbrie.FHDefs

/-! # QPT2CatCode · the code of the canonical Type II catalogue (package T2A)

Round QA (2026-12-07), package **T2A** of `QP_workorder.md`; log `QP_T2A_log.md`.

Sources. `CP2_TypeII_Structure.md` (CP2-T) §4 (class semantics, charge reconstruction), §6 ("a
decodable bitstring count, not a product over an uncounted collection of shapes"), §8 (Theorem
CP2-TypedCatalogue: at most `exp(E_enc n)` distinct **kept-denominator descriptions**);
`CP2_Event_Prices.md` (CP2-P) §3 (the local-history encoder, (3.3)), §6.6 ((6.9), (6.10)).

This file is physics-free. It fixes

* `T2Class`: a **kept-denominator description** (CP2-T §8): the local hard mask, the local birth
  record, the kept rows (clock, reset window, label pair on the window, with multiplicity) and the
  recorded pivot births. The labels of a row are stored **relative to the plus label** (the set of
  sites of the window where the label differs from `+`), so `+` is the empty set;
* a **label-flow machine** (`Op`, `step`, `execOps`): a stack machine with a cursor and a current
  label pair; `flipL`/`flipR` add a charge (XOR on a window at the cursor), `swap` is the adjoint,
  `copyLR` the diagonal branch, `copyRL` passes to the next factor of a word, `clear` the plus
  pair, `push`/`pop` descend/return in the tree, `ret` returns keeping the running (right) label
  (threaded charge flow: a vertex's right label is its left label plus its children's charges),
  `restR` restores the running label on a window (zero charge on a shell's end cells), `row` emits a kept row with the current pair,
  `birth`/`mask` record the local history (CP2-P §3) and pivots. This is CP2-T §4.1's charge
  reconstruction in XOR form on spin configurations (cells are sets of sites, CP2-P §3: the label
  index set of a full cell has `2^{|cell|}` elements);
* a **self-delimiting binary code** for the machine's programs (`natCode`, `intCode`, `bitsCode`,
  `encOp`, `assemble`) with its parser (`parseAll`) and the round trip
  `parseAll (assemble ops) = some ops` (`parseAll_assemble`);
* the decoder `dec q w` (parse, then run from the anchor `q`) and `dec_assemble`;
* the catalogue `cat q ℓ Y` = the descriptions decoded from bitstrings of length `< ℓ` that pass the
  filter `Y` and its count `card_cat_le` (`≤ 2^ℓ`).

Everything here is proved; nothing is a hypothesis. -/

set_option autoImplicit false

namespace QPT2Cat

open PX.FH

/-! ## Descriptions -/

/-- **A kept row** (CP2-T (4.1)): its clock `t` (the formal run's step index), its reset window
`I`, and its label pair on `I`, each as the set of sites of `I` where the label differs from `+`. -/
structure KRow where
  t : ℕ
  I : PP.Iv
  z : Finset ℤ
  z' : Finset ℤ
  deriving DecidableEq

/-- **A kept-denominator description** of a Type II class (CP2-T §8, CP2-P §6.6): the local hard
mask, the local birth record, the kept rows (with multiplicity, in order) and the recorded pivot
births (whose gates define the angular part of `D_c`). Independent of the volume. -/
structure T2Class where
  mask : Finset ℤ
  hist : List BirthRec
  rows : List KRow
  piv : List BirthRec
  deriving DecidableEq

/-! ## Self-delimiting naturals, integers and bit lists -/

/-- The doubled-bit code: `0 ↦ [false]`, `m ↦ true :: (m odd) :: natCode (m / 2)`. -/
def natCode : ℕ → List Bool
  | 0 => [false]
  | m + 1 => true :: decide ((m + 1) % 2 = 1) :: natCode ((m + 1) / 2)
decreasing_by omega

/-- Its decoder. -/
def natDec : List Bool → Option (ℕ × List Bool)
  | false :: r => some (0, r)
  | true :: d :: r => (natDec r).map fun p => (2 * p.1 + (if d then 1 else 0), p.2)
  | _ => none

theorem natDec_code (m : ℕ) (r : List Bool) : natDec (natCode m ++ r) = some (m, r) := by
  induction m using Nat.strong_induction_on generalizing r with
  | _ m ih =>
    cases m with
    | zero => rw [natCode]; rfl
    | succ m =>
      rw [natCode]
      simp only [List.cons_append, natDec]
      rw [ih _ (by omega)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      by_cases h : (m + 1) % 2 = 1
      · simp only [h, decide_true, ↓reduceIte]
        omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega

/-- The number of binary digits. -/
def nbits : ℕ → ℕ
  | 0 => 0
  | m + 1 => nbits ((m + 1) / 2) + 1
decreasing_by omega

theorem natCode_length (m : ℕ) : (natCode m).length = 2 * nbits m + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [natCode, nbits]; rfl
    | succ m =>
      rw [natCode, nbits]
      simp only [List.length_cons]
      rw [ih _ (by omega)]
      omega

theorem nbits_le_of_lt_pow {m k : ℕ} (h : m < 2 ^ k) : nbits m ≤ k := by
  induction k generalizing m with
  | zero =>
    have : m = 0 := Nat.lt_one_iff.mp h
    subst this
    rw [nbits]
  | succ k ih =>
    cases m with
    | zero => rw [nbits]; exact Nat.zero_le _
    | succ m =>
      rw [nbits]
      have : (m + 1) / 2 < 2 ^ k := by
        rw [pow_succ] at h
        omega
      have := ih this
      omega

/-- Signed integers: a sign bit, then the absolute value. -/
def intCode (z : ℤ) : List Bool := decide (z < 0) :: natCode z.natAbs

def intDec : List Bool → Option (ℤ × List Bool)
  | b :: r => (natDec r).map fun p => (if b then -(p.1 : ℤ) else (p.1 : ℤ), p.2)
  | [] => none

theorem intDec_code (z : ℤ) (r : List Bool) : intDec (intCode z ++ r) = some (z, r) := by
  simp only [intCode, List.cons_append, intDec, natDec_code, Option.map_some, Option.some.injEq,
    Prod.mk.injEq, and_true]
  by_cases h : z < 0
  · simp only [h, decide_true, ↓reduceIte]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

theorem intCode_length (z : ℤ) : (intCode z).length = 2 * nbits z.natAbs + 2 := by
  simp only [intCode, List.length_cons, natCode_length]

/-- A bit list: its length, then the bits. -/
def bitsCode (b : List Bool) : List Bool := natCode b.length ++ b

def bitsDec (r : List Bool) : Option (List Bool × List Bool) :=
  (natDec r).bind fun p => if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

theorem bitsDec_code (b r : List Bool) : bitsDec (bitsCode b ++ r) = some (b, r) := by
  simp only [bitsDec, bitsCode, List.append_assoc, natDec_code, Option.bind_some,
    List.length_append, Nat.le_add_right, ↓reduceIte, List.take_left, List.drop_left]

theorem bitsCode_length (b : List Bool) :
    (bitsCode b).length = 2 * nbits b.length + 1 + b.length := by
  simp only [bitsCode, List.length_append, natCode_length]

/-! ## The label-flow machine -/

/-- **The operations of the label-flow machine.** Intervals are given relative to the cursor as
`(offset, length)`. -/
inductive Op
  /-- descend: save cursor and label pair -/
  | push
  /-- return: restore them -/
  | pop
  /-- move the cursor -/
  | move (d : ℤ)
  /-- XOR a charge into the left label on the window starting at the cursor -/
  | flipL (b : List Bool)
  /-- XOR a charge into the right label on the window starting at the cursor -/
  | flipR (b : List Bool)
  /-- the adjoint: exchange the two labels -/
  | swap
  /-- the diagonal branch: right label := left label -/
  | copyLR
  /-- the next factor of a word: left label := right label -/
  | copyRL
  /-- the plus pair on `[cursor, cursor + len)` -/
  | clear (len : ℕ)
  /-- emit a kept row at clock `t` on the window `(lo, len)` with the current pair -/
  | row (t : ℕ) (lo : ℤ) (len : ℕ)
  /-- record a birth `(k, C, B, S)`; `piv`: it is also a recorded pivot -/
  | birth (k : ℕ) (C B S : ℤ × ℕ) (piv : Bool)
  /-- record hard-mask sites on the window starting at the cursor -/
  | mask (b : List Bool)
  /-- return keeping the right (running) label: restore cursor and left label only -/
  | ret
  /-- restore the right label on the window `(lo, len)` from the top of the stack (a shell's zero
  charge on its end cells) -/
  | restR (lo : ℤ) (len : ℕ)
  deriving DecidableEq

/-- The machine's state. -/
structure MSt where
  cur : ℤ
  zl : ℤ → Bool
  zr : ℤ → Bool
  stack : List (ℤ × (ℤ → Bool) × (ℤ → Bool))
  mask : Finset ℤ
  hist : List BirthRec
  rows : List KRow
  piv : List BirthRec

/-- The interval `[c + p.1, c + p.1 + p.2]`. -/
def mkIv (c : ℤ) (p : ℤ × ℕ) : PP.Iv := ⟨c + p.1, c + p.1 + p.2, by omega⟩

/-- The bit of `b` at site `x` for a window starting at `c` (`false` outside). -/
def bitAt (c : ℤ) (b : List Bool) (x : ℤ) : Bool :=
  if c ≤ x then b.getD (x - c).toNat false else false

/-- XOR of a window of bits into a label. -/
def xorAt (z : ℤ → Bool) (c : ℤ) (b : List Bool) : ℤ → Bool := fun x => xor (z x) (bitAt c b x)

/-- The sites of `I` where the label is set. -/
def upIn (z : ℤ → Bool) (I : PP.Iv) : Finset ℤ :=
  (Finset.Icc I.lo I.hi).filter fun x => z x = true

/-- The sites of the window starting at `c` whose bit is set. -/
def sitesOf (c : ℤ) (b : List Bool) : Finset ℤ :=
  ((Finset.range b.length).filter fun i => b.getD i false = true).image fun i : ℕ => c + (i : ℤ)

/-- One step of the machine (`none`: `pop` on an empty stack). -/
def step : Op → MSt → Option MSt
  | .push, s => some { s with stack := (s.cur, s.zl, s.zr) :: s.stack }
  | .pop, s => match s.stack with
    | [] => none
    | (c, l, r) :: st => some { s with cur := c, zl := l, zr := r, stack := st }
  | .move d, s => some { s with cur := s.cur + d }
  | .flipL b, s => some { s with zl := xorAt s.zl s.cur b }
  | .flipR b, s => some { s with zr := xorAt s.zr s.cur b }
  | .swap, s => some { s with zl := s.zr, zr := s.zl }
  | .copyLR, s => some { s with zr := s.zl }
  | .copyRL, s => some { s with zl := s.zr }
  | .clear len, s => some { s with
      zl := fun x => if s.cur ≤ x ∧ x < s.cur + len then false else s.zl x,
      zr := fun x => if s.cur ≤ x ∧ x < s.cur + len then false else s.zr x }
  | .row t lo len, s => some { s with
      rows := s.rows ++ [⟨t, mkIv s.cur (lo, len), upIn s.zl (mkIv s.cur (lo, len)),
        upIn s.zr (mkIv s.cur (lo, len))⟩] }
  | .birth k C B S piv, s =>
      let β : BirthRec := ⟨k, mkIv s.cur C, mkIv s.cur B, mkIv s.cur S⟩
      some { s with hist := s.hist ++ [β], piv := if piv then s.piv ++ [β] else s.piv }
  | .mask b, s => some { s with mask := s.mask ∪ sitesOf s.cur b }
  | .ret, s => match s.stack with
    | [] => none
    | (c, l, _) :: st => some { s with cur := c, zl := l, stack := st }
  | .restR lo len, s => match s.stack with
    | [] => none
    | (_, _, r) :: _ => some { s with zr := fun x =>
        if s.cur + lo ≤ x ∧ x ≤ s.cur + lo + len then r x else s.zr x }

/-- Run a program. -/
def execOps : List Op → MSt → Option MSt
  | [], s => some s
  | o :: os, s => (step o s).bind (execOps os)

theorem execOps_append (os os' : List Op) (s : MSt) :
    execOps (os ++ os') s = (execOps os s).bind (execOps os') := by
  induction os generalizing s with
  | nil => rfl
  | cons o os ih =>
    simp only [List.cons_append, execOps]
    cases step o s with
    | none => rfl
    | some s' => exact ih s'

/-- The start at the anchor `q` (the left end of the residual box): plus labels, empty record. -/
def init (q : ℤ) : MSt := ⟨q, fun _ => false, fun _ => false, [], ∅, [], [], []⟩

/-- The description read off a final state. -/
def toClass (s : MSt) : T2Class := ⟨s.mask, s.hist, s.rows, s.piv⟩

/-! ## The code of a program -/

def ivCode (p : ℤ × ℕ) : List Bool := intCode p.1 ++ natCode p.2

def ivDec (r : List Bool) : Option ((ℤ × ℕ) × List Bool) :=
  (intDec r).bind fun a => (natDec a.2).map fun b => ((a.1, b.1), b.2)

theorem ivDec_code (p : ℤ × ℕ) (r : List Bool) : ivDec (ivCode p ++ r) = some (p, r) := by
  simp only [ivDec, ivCode, List.append_assoc, intDec_code, Option.bind_some, natDec_code,
    Option.map_some]

/-- **The code of one operation**: its opcode (`natCode`), then its fields. -/
def encOp : Op → List Bool
  | .push => natCode 0
  | .pop => natCode 1
  | .move d => natCode 2 ++ intCode d
  | .flipL b => natCode 3 ++ bitsCode b
  | .flipR b => natCode 4 ++ bitsCode b
  | .swap => natCode 5
  | .copyLR => natCode 6
  | .copyRL => natCode 7
  | .clear len => natCode 8 ++ natCode len
  | .row t lo len => natCode 9 ++ natCode t ++ intCode lo ++ natCode len
  | .birth k C B S piv => natCode 10 ++ natCode k ++ ivCode C ++ ivCode B ++ ivCode S ++ [piv]
  | .mask b => natCode 11 ++ bitsCode b
  | .ret => natCode 12
  | .restR lo len => natCode 13 ++ intCode lo ++ natCode len

/-- Parse one operation. -/
def parseOp (r : List Bool) : Option (Op × List Bool) :=
  (natDec r).bind fun p =>
    match p.1 with
    | 0 => some (.push, p.2)
    | 1 => some (.pop, p.2)
    | 2 => (intDec p.2).map fun q => (.move q.1, q.2)
    | 3 => (bitsDec p.2).map fun q => (.flipL q.1, q.2)
    | 4 => (bitsDec p.2).map fun q => (.flipR q.1, q.2)
    | 5 => some (.swap, p.2)
    | 6 => some (.copyLR, p.2)
    | 7 => some (.copyRL, p.2)
    | 8 => (natDec p.2).map fun q => (.clear q.1, q.2)
    | 9 => (natDec p.2).bind fun t => (intDec t.2).bind fun lo => (natDec lo.2).map fun len =>
        (.row t.1 lo.1 len.1, len.2)
    | 10 => (natDec p.2).bind fun k => (ivDec k.2).bind fun C => (ivDec C.2).bind fun B =>
        (ivDec B.2).bind fun S => match S.2 with
          | b :: rest => some (.birth k.1 C.1 B.1 S.1 b, rest)
          | [] => none
    | 11 => (bitsDec p.2).map fun q => (.mask q.1, q.2)
    | 12 => some (.ret, p.2)
    | 13 => (intDec p.2).bind fun lo => (natDec lo.2).map fun len => (.restR lo.1 len.1, len.2)
    | _ => none

theorem parseOp_encOp (o : Op) (r : List Bool) : parseOp (encOp o ++ r) = some (o, r) := by
  cases o with
  | push => rw [encOp, parseOp, natDec_code]; rfl
  | pop => rw [encOp, parseOp, natDec_code]; rfl
  | move d => rw [encOp, parseOp, List.append_assoc, natDec_code]; dsimp only [Option.bind_some]; rw [intDec_code]; rfl
  | flipL b => rw [encOp, parseOp, List.append_assoc, natDec_code]; dsimp only [Option.bind_some]; rw [bitsDec_code]; rfl
  | flipR b => rw [encOp, parseOp, List.append_assoc, natDec_code]; dsimp only [Option.bind_some]; rw [bitsDec_code]; rfl
  | swap => rw [encOp, parseOp, natDec_code]; rfl
  | copyLR => rw [encOp, parseOp, natDec_code]; rfl
  | copyRL => rw [encOp, parseOp, natDec_code]; rfl
  | clear len => rw [encOp, parseOp, List.append_assoc, natDec_code]; dsimp only [Option.bind_some]; rw [natDec_code]; rfl
  | row t lo len =>
    rw [encOp, parseOp, List.append_assoc, List.append_assoc, List.append_assoc, natDec_code]
    dsimp only [Option.bind_some]
    rw [natDec_code, Option.bind_some, intDec_code, Option.bind_some, natDec_code]; rfl
  | birth k C B S piv =>
    rw [encOp, parseOp, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, natDec_code]
    dsimp only [Option.bind_some]
    rw [natDec_code]
    dsimp only [Option.bind_some]
    rw [ivDec_code]
    dsimp only [Option.bind_some]
    rw [ivDec_code]
    dsimp only [Option.bind_some]
    rw [ivDec_code]; rfl
  | mask b => rw [encOp, parseOp, List.append_assoc, natDec_code]; dsimp only [Option.bind_some]; rw [bitsDec_code]; rfl
  | ret => rw [encOp, parseOp, natDec_code]; rfl
  | restR lo len =>
    rw [encOp, parseOp, List.append_assoc, List.append_assoc, natDec_code]
    dsimp only [Option.bind_some]
    rw [intDec_code, Option.bind_some, natDec_code]; rfl

theorem encOp_ne_nil (o : Op) : encOp o ≠ [] := by
  cases o <;> simp only [encOp, natCode, List.cons_append, ne_eq, reduceCtorEq, not_false_eq_true]

/-- **The code of a program**: the concatenation of the codes of its operations. -/
def assemble (os : List Op) : List Bool := (os.map encOp).flatten

theorem assemble_cons (o : Op) (os : List Op) : assemble (o :: os) = encOp o ++ assemble os :=
  rfl

theorem length_le_assemble (os : List Op) : os.length ≤ (assemble os).length := by
  induction os with
  | nil => exact Nat.zero_le _
  | cons o os ih =>
    rw [assemble_cons, List.length_append, List.length_cons]
    have : 1 ≤ (encOp o).length := List.length_pos_iff.mpr (encOp_ne_nil o)
    omega

/-- Parse a whole bitstring (fuel: its length; every operation uses at least one bit). -/
def parse : List Bool → ℕ → Option (List Op)
  | [], _ => some []
  | _ :: _, 0 => none
  | b :: r, fuel + 1 => (parseOp (b :: r)).bind fun p => (parse p.2 fuel).map (p.1 :: ·)

def parseAll (w : List Bool) : Option (List Op) := parse w w.length

theorem parse_assemble (os : List Op) :
    ∀ fuel, os.length ≤ fuel → parse (assemble os) fuel = some os := by
  induction os with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons o os ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by rw [List.length_cons] at hf; omega⟩
    rw [assemble_cons]
    obtain ⟨b, r, hbr⟩ := List.exists_cons_of_ne_nil (encOp_ne_nil o)
    have h1 : encOp o ++ assemble os = b :: (r ++ assemble os) := by rw [hbr]; rfl
    rw [h1, parse, ← h1, parseOp_encOp]
    simp only [Option.bind_some]
    rw [ih f (by rw [List.length_cons] at hf; omega)]
    rfl

theorem parseAll_assemble (os : List Op) : parseAll (assemble os) = some os :=
  parse_assemble os _ (length_le_assemble os)

/-! ## The decoder -/

/-- **The decoder** at the anchor `q`: parse the bitstring, run the program from `init q`, read off
the description. -/
def dec (q : ℤ) (w : List Bool) : Option T2Class :=
  (parseAll w).bind fun os => (execOps os (init q)).map toClass

theorem dec_assemble (q : ℤ) (os : List Op) :
    dec q (assemble os) = (execOps os (init q)).map toClass := by
  simp only [dec, parseAll_assemble, Option.bind_some]

/-- The empty program decodes to the empty description. -/
theorem dec_nil (q : ℤ) : dec q [] = some ⟨∅, [], [], []⟩ :=
  rfl

/-! ## Bitstrings of bounded length -/

/-- All bitstrings of length `< ℓ`. -/
def words (ℓ : ℕ) : Finset (List Bool) :=
  (Finset.range ℓ).biUnion fun k => (Finset.univ : Finset (Fin k → Bool)).image List.ofFn

theorem mem_words {ℓ : ℕ} {w : List Bool} : w ∈ words ℓ ↔ w.length < ℓ := by
  simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨k, hk, f, rfl⟩
    rwa [List.length_ofFn]
  · intro h
    exact ⟨w.length, h, fun i => w.get i, List.ofFn_get w⟩

theorem card_words_le (ℓ : ℕ) : (words ℓ).card ≤ 2 ^ ℓ := by
  have h1 : (words ℓ).card ≤ ∑ k ∈ Finset.range ℓ, 2 ^ k := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, le_refl]
  have h2 : ∀ m, ∑ k ∈ Finset.range m, 2 ^ k < 2 ^ m := by
    intro m
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, zero_lt_one]
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  exact h1.trans (h2 ℓ).le

/-! ## The catalogue and its count -/

open scoped Classical in
/-- **The catalogue** at the anchor `q` with code budget `ℓ` and filter `Y`: the descriptions
decoded from a bitstring of length `< ℓ` that pass `Y`. -/
noncomputable def cat (q : ℤ) (ℓ : ℕ) (Y : T2Class → Prop) : Finset T2Class :=
  (Finset.eraseNone ((words ℓ).image (dec q))).filter Y

theorem mem_cat {q : ℤ} {ℓ : ℕ} {Y : T2Class → Prop} {c : T2Class} :
    c ∈ cat q ℓ Y ↔ (∃ w : List Bool, w.length < ℓ ∧ dec q w = some c) ∧ Y c := by
  classical
  simp only [cat, Finset.mem_filter, Finset.mem_eraseNone, Finset.mem_image, mem_words]

/-- **The count** `|cat| ≤ 2^ℓ`. -/
theorem card_cat_le (q : ℤ) (ℓ : ℕ) (Y : T2Class → Prop) : (cat q ℓ Y).card ≤ 2 ^ ℓ := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  refine (Finset.card_le_card_of_injOn (t := (words ℓ).image (dec q)) (fun o => some o)
    (fun c hc => Finset.mem_eraseNone.mp hc)
    (fun a _ b _ h => Option.some_injective _ h)).trans (Finset.card_image_le.trans
      (card_words_le ℓ))

/-- Membership from a program: a program whose code is shorter than `ℓ` puts its description into
the catalogue (if it passes the filter). -/
theorem mem_cat_of_prog {q : ℤ} {ℓ : ℕ} {Y : T2Class → Prop} {os : List Op} {s : MSt}
    (hrun : execOps os (init q) = some s) (hlen : (assemble os).length < ℓ) (hY : Y (toClass s)) :
    toClass s ∈ cat q ℓ Y :=
  mem_cat.mpr ⟨⟨assemble os, hlen, by rw [dec_assemble, hrun]; rfl⟩, hY⟩

end QPT2Cat
