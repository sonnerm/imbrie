import imbrie.AJGood
import imbrie.BirthStage
import imbrie.PXCells
import imbrie.CrowdedLocal
import imbrie.ext.bounded_mbl.SweepObservables
/-! # PX · the state between passes (spec `PX_spec.md` §1.2, Definitions 2.1–2.4)

* `Params`: every number of spec 1.2 / §9 as a parameter (`s`, the schedule `a`, `C_ph`, the
  cutoff `χ`, `K_sh`, `C_res`, `C_ref`, `C_invt`, `κ`, `B`, `ε`), and the three numbers of the
  crowding amendment (`PX_spec_crowding.md` 2.1: `β`, the first crowding clock `kc : ℕ∞`, `δ_aux`;
  defaults `1/2, ⊤, 1`: with `kc = ⊤` the pass is the spec's, exactly); derived `γ = ε^B`,
  `Γ = ε^{B-1}`, `δ_p = ε^{κ p}`, the shell floor `a′_k` (`ashell k`), `D_{k-1}` (`Dprev k`, now
  with `a′`). `Params.Valid` collects the inequalities of 1.2 and of (Sch) that the rule-stable
  theorems assume; nothing is specialized.
* Atoms of three kinds (`AtomKind`: bare / positive / table), records, pending records with a
  base, ledgers on arbitrary index types (pattern of `PU.SFam`), and `State`.
* `WellFormed`: the invariants (J1)–(J10) of Definition 2.2, plus (J0), the typing clauses of
  2.1.4–2.1.6 that Lean types cannot express (Hermitian, `p ≥ 1`, `α > 0`, the bare atoms are the
  bare terms of `boxHam`, booked on the cells meeting their sites, `Σ_g ⊆ B_g` for pending).
* `Atom.raw` (Definition 2.3, the raw budget of an item), `init` (Definition 2.4) and
  `init_wellFormed`: the initial state is well formed for a unit sample. -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace PX

open MBL Matrix ImbrieModel

/-! ## Parameters (spec 1.2, §9) -/

/-- All numbers fixed before the run (spec 1.2, §9). No value is fixed here. -/
structure Params where
  /-- width constant `s` of (J3) (spec: `s = 3`). -/
  s : ℕ
  /-- the schedule `a_k` (floors); `b_k := a_{k+1}`. -/
  a : ℕ → ℕ
  /-- the physical length constant of the length tests W2, W6 and of (J7). -/
  Cph : ℝ
  /-- the cutoff of W4. -/
  χ : Birth.Stage.Cutoff
  /-- the shell weight constant of W5. -/
  Ksh : ℝ
  /-- the residual weight constant of W8 and (J10). -/
  Cres : ℝ
  /-- the raw reference constant of (J8). -/
  Cref : ℝ
  /-- the inventory exponent of `D_k` (spec 6.26, 9.1). -/
  Cinvt : ℝ
  κ : ℝ
  B : ℝ
  ε : ℝ
  /-- crowding amendment 2.1: the crowding fraction `β` (a principal of grade `n` is crowded when
  booked on at most `s ⌊β n⌋` cells; its paid grade is at most `⌊β n⌋`). -/
  β : ℝ := 1 / 2
  /-- crowding amendment 2.1: the first crowding clock `k_c` (`⊤` = never: the spec's pass). -/
  kc : ℕ∞ := ⊤
  /-- crowding amendment 2.1: the reserve `δ_aux`, folded into the weight of a crowded shell. -/
  δaux : ℝ := 1
  /-- decision T (`RT_log.md`): the radius factor of the window of W4 at a booking of a partition
  of `Λ = Fin L` at a clock; the window of a record is `rq · δ_{p_g}` (`Weak.win`). The default
  `1` is the grade-only window `δ_{p_g}` of the spec; the rule's value is the radius `r_{Q_g}` of
  the box of the booking for a fixed sample and origin (`RT.rqW`). -/
  rq : (L : ℕ) → (Pt : Partition L) → Finset (Fin Pt.n) → ℕ → ℝ := fun _ _ _ _ => 1

namespace Params
variable (P : Params)

/-- `b_k = a_{k+1}`. -/
def b (k : ℕ) : ℕ := P.a (k + 1)
/-- The coupling `γ = ε^B`. -/
def γ : ℝ := P.ε ^ P.B
/-- `Γ = γ/ε = ε^{B-1}`. -/
def Γ : ℝ := P.ε ^ (P.B - 1)
/-- The cutoff scale `δ_p = ε^{κ p}` of W4. -/
def δ (p : ℕ) : ℝ := P.ε ^ (P.κ * p)
/-- The majorant `α Γ^p`. -/
def M (α : ℝ) (p : ℕ) : ℝ := α * P.Γ ^ p

/-- The majorant `S = α γ^p` (crowding amendment 2.3; the strong bound of a crowded shell). -/
def S (α : ℝ) (p : ℕ) : ℝ := α * P.γ ^ p

/-- Crowding amendment 2.1: the shell floor `a′_k = ⌊β a_k⌋` for `k ≥ k_c`, `a′_k = a_k` for
`k < k_c`. -/
def ashell (k : ℕ) : ℕ := if P.kc ≤ (k : ℕ∞) then ⌊P.β * P.a k⌋₊ else P.a k

/-- `Dprev k = D_{k-1}` of spec 9.1 with the shell floor of the amendment (3.3):
`D_{-1} = 1`, `D_k = D_{k-1} exp(C_invt log(e a′_k)/a′_k)`. -/
def Dprev : ℕ → ℝ
  | 0 => 1
  | k + 1 => Dprev k * Real.exp (P.Cinvt * Real.log (Real.exp 1 * P.ashell k) / P.ashell k)

/-- The inequalities of spec 1.2 and of (Sch) (crowding amendment 2.1) assumed by the
rule-stable theorems. (`Λᶜ < ∞`, (C-res), (C-aux), (C-lo), `q_* ≤ θ_0`, (C-loc) are hypotheses
of the theorems that use them (`Small`), not of the rule.) `a_{k+1} ≤ 2 a_k` is the theorem
`Valid.a_double`; `a′_k ≥ 1` is `Valid.one_le_ashell`. -/
structure Valid : Prop where
  three_le_s : 3 ≤ P.s
  one_le_a0 : 1 ≤ P.a 0
  a_mono : StrictMono P.a
  /-- (Sch): `a_{k+1} ≤ a_k + a′_k`. -/
  a_step : ∀ k, P.a (k + 1) ≤ P.a k + P.ashell k
  β_pos : 0 < P.β
  β_lt_one : P.β < 1
  δaux_pos : 0 < P.δaux
  δaux_le_one : P.δaux ≤ 1
  Cph : 3 ≤ P.Cph
  Ksh : 1 ≤ P.Ksh
  Cres : 2 ≤ P.Cres
  Cref : 0 ≤ P.Cref
  κ_pos : 0 < P.κ
  one_lt_B : 1 < P.B
  ε_pos : 0 < P.ε
  ε_lt_one : P.ε < 1

/-- `a′_k ≤ a_k` (`β < 1`). -/
theorem ashell_le_a {P : Params} (hP : P.Valid) (k : ℕ) : P.ashell k ≤ P.a k := by
  unfold ashell
  split_ifs
  · apply Nat.floor_le_of_le
    have : (0 : ℝ) ≤ P.a k := Nat.cast_nonneg _
    nlinarith [hP.β_lt_one]
  · exact le_rfl

/-- `a_{k+1} ≤ 2 a_k`, from (Sch) (the field of the spec's `Valid`). -/
theorem Valid.a_double {P : Params} (hP : P.Valid) (k : ℕ) : P.a (k + 1) ≤ 2 * P.a k := by
  have := hP.a_step k; have := ashell_le_a hP k; omega

/-- `a′_k ≥ 1`, from `a_k < a_{k+1} ≤ a_k + a′_k`. -/
theorem Valid.one_le_ashell {P : Params} (hP : P.Valid) (k : ℕ) : 1 ≤ P.ashell k := by
  have h1 := hP.a_step k; have h2 : P.a k < P.a (k + 1) := hP.a_mono (Nat.lt_succ_self k); omega

/-- `a′_k = ⌊β a_k⌋` from the first crowding clock on. -/
theorem ashell_of_le {k : ℕ} (h : P.kc ≤ (k : ℕ∞)) : P.ashell k = ⌊P.β * P.a k⌋₊ := by
  unfold ashell; rw [ite_eq_left_iff.2 (fun h' => absurd h h')]

/-- **Reduction to the spec (`k_c = ⊤`)**: the shell floor is the floor. -/
theorem ashell_of_top (h : P.kc = ⊤) (k : ℕ) : P.ashell k = P.a k := by
  unfold ashell; rw [h]; simp

end Params

/-! ## Bare terms of `boxHam` (spec 1.1) -/

/-- Sites of a bare term: a field `inl i` sits at `i`; the bond `inr k` sits on `{k-1, k}`
clipped to the box (the two end bonds are one-site atoms; for `L = 0` the scalar bond has no
site). -/
def bareSites {L : ℕ} : Fin L ⊕ Fin (L + 1) → Finset (Fin L)
  | .inl i => {i}
  | .inr k => Finset.univ.filter fun i : Fin L => i.val + 1 = k.val ∨ i.val = k.val

/-- The bare term itself, a real diagonal operator: `h_i Z_i` or `J_k Z_{k-1} Z_k` (with the
frozen `+1` outside the box), as in `ImbrieModel.bareEnergy`. -/
def bareTerm {L : ℕ} (ω : Disorder) (o : ℤ) : Fin L ⊕ Fin (L + 1) → Op L
  | .inl i => diagonal fun s => ((field ω (o + (i.val : ℤ)) * spinSign (s i) : ℝ) : ℂ)
  | .inr k => diagonal fun s =>
      ((bond ω (o + (k.val : ℤ) - 1) * leftSpin s k * rightSpin s k : ℝ) : ℂ)

/-! ## Atoms, records, ledgers (Definition 2.1) -/

/-- The three kinds of atoms of the reference (2.1.4), with their kind-specific data. -/
inductive AtomKind (L : ℕ) where
  /-- a field or bond of `boxHam`, not yet assigned. -/
  | bare (src : Fin L ⊕ Fin (L + 1))
  /-- a promoted diagonal part: grade `p`, anchor `x`, weight `α`, and the physical interval
  `I⁰` of its source at promotion (immutable). -/
  | pos (p : ℕ) (x : Fin L) (α : ℝ) (I0 : Finset (Fin L))
  /-- a table: its core `K_τ` (owner label) and its raw budget `ρ_τ`; its cell is its booking. -/
  | table (core : Finset (Fin L)) (ρ : ℝ)

/-- An atom: a diagonal Hermitian operator with a booking `Σ_d` in the current partition. -/
structure Atom (L n : ℕ) where
  op : Op L
  kind : AtomKind L
  book : Finset (Fin n)

namespace Atom
variable {L n : ℕ} (d : Atom L n)

def IsBare : Prop := ∃ src, d.kind = .bare src
def IsPos : Prop := ∃ p x α I0, d.kind = .pos p x α I0
def IsTable : Prop := ∃ K ρ, d.kind = .table K ρ

/-- Grade of a positive atom (`0` for the other kinds: they never index a shell). -/
def grade : ℕ := match d.kind with | .pos p _ _ _ => p | _ => 0
/-- Weight of a positive atom (`1` for the other kinds). -/
def weight : ℝ := match d.kind with | .pos _ _ α _ => α | _ => 1

/-- Definition 2.3, one item: the raw budget `ρ_τ` of a table, the norm of any other atom. A new
table's budget is the sum of `raw` over the atoms assigned to it plus the norms of the pending
records assigned to it (`PXStrong`). -/
def raw : ℝ := match d.kind with | .table _ ρ => ρ | _ => ‖d.op‖

/-- Rebooking onto another partition (spec 1.4, (S5)): only the booking changes. -/
def rebook {L : ℕ} (Pt Q : Partition L) (d : Atom L Pt.n) : Atom L Q.n :=
  { d with book := Pt.rebook Q d.book }

end Atom

/-- An ordinary record `g = (F_g, p_g, x_g, α_g, Σ_g)` (2.1.5). -/
structure Record (L n : ℕ) where
  op : Op L
  grade : ℕ
  anchor : Fin L
  weight : ℝ
  book : Finset (Fin n)

/-- A pending record: a record with a base `B_g ⊇ Σ_g` (2.1.6). -/
structure PRecord (L n : ℕ) extends Record L n where
  base : Finset (Fin n)

/-- The ordinary ledger: an arbitrary index type (pattern of `PU.SFam`, spec 2.5). -/
structure Ledger (L n : ℕ) where
  idx : Type
  entry : idx → Record L n

/-- The pending stock. -/
structure PLedger (L n : ℕ) where
  idx : Type
  entry : idx → PRecord L n

/-! ## The state (Definition 2.1) -/

/-- A state between passes (Definition 2.1). The frame is `S·U` with `S = ∏_c S_c`
(`gates (parts gate)`, the format of `PMLimit.StageOutputs`). -/
structure State (L : ℕ) where
  /-- 2.1.1 the next clock. -/
  k : ℕ
  /-- 2.1.2 the partition. -/
  part : Partition L
  /-- 2.1.2 flag: `true` = part, `false` = singleton (one site, never produced by a strong step). -/
  isPart : Fin part.n → Bool
  /-- 2.1.3 the cell gates `S_c`. -/
  gate : Fin part.n → unitaryGroup (Config L) ℂ
  /-- 2.1.3 the weak frame `U`. -/
  U : unitaryGroup (Config L) ℂ
  /-- 2.1.8 the fixed "plus" label; the plus label of a cell is its restriction. -/
  plus : Config L
  /-- 2.1.4 the atoms of the reference: a finite family. -/
  aIdx : Type
  aFin : Fintype aIdx
  atom : aIdx → Atom L part.n
  /-- 2.1.5 the ordinary ledger. -/
  ord : Ledger L part.n
  /-- 2.1.6 the pending stock. -/
  pend : PLedger L part.n
  /-- 2.1.7 the raw registers `N⁺(y,p)`, `N^R(y,p)`. -/
  Npos : Fin L → ℕ → ℝ
  Nres : Fin L → ℕ → ℝ

attribute [instance] State.aFin

namespace State
variable {L : ℕ} (X : State L)

/-- `S = ∏_c S_c`. -/
def S : unitaryGroup (Config L) ℂ := BHComponents.gates (X.part.parts X.gate)
/-- The frame `W = S·U`. -/
def frame : unitaryGroup (Config L) ℂ := X.S * X.U
/-- The reference `D = Σ_d d`. -/
def D : Op L := ∑ j, (X.atom j).op
/-- The working Hamiltonian `S U H U* S*`. -/
def work (H : Op L) : Op L := Imbrie.inEigenbasis X.frame H

/-- Records of one grade are finitely many (spec 2.1.5, 2.5). Not part of `WellFormed`: a lemma
about reached states (work order, item `GF`). -/
def GradedFinite : Prop := ∀ p, Set.Finite {i | (X.ord.entry i).grade = p}

/-- The forced-birth clause of (J4) for the pending class: `𝒬 = ∅` between passes. -/
def NoPending : Prop := IsEmpty X.pend.idx

end State

/-! ## The invariants (Definition 2.2) -/

section WF
variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ) (X : State L)

/-- (J0) typing of 2.1.4–2.1.6 not expressed by the Lean types. -/
structure J0 : Prop where
  ord : ∀ i, (X.ord.entry i).op.IsHermitian ∧ 1 ≤ (X.ord.entry i).grade ∧ 0 < (X.ord.entry i).weight
  pend : ∀ q, (X.pend.entry q).op.IsHermitian ∧ 1 ≤ (X.pend.entry q).grade ∧
    0 < (X.pend.entry q).weight ∧ (X.pend.entry q).book ⊆ (X.pend.entry q).base
  atom_herm : ∀ j, (X.atom j).op.IsHermitian
  bare : ∀ j src, (X.atom j).kind = .bare src →
    (X.atom j).op = bareTerm ω o src ∧ (X.atom j).book = X.part.meeting (bareSites src)
  pos : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → 1 ≤ p ∧ 0 < α

/-- (J1) shape: each gate is supported on its cell; a singleton has one site and gate `1`. -/
structure J1 : Prop where
  gate : ∀ c, MFI.SupportedOn (X.part.cell c) (X.gate c).val
  single : ∀ c, X.isPart c = false → (X.part.cell c).card = 1 ∧ X.gate c = 1

/-- (J2) booking. Pending records: the operator is supported on the base, the anchor lies in the
booking (decision D3 of the work order). -/
structure J2 : Prop where
  ord : ∀ i, MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op ∧
    (X.ord.entry i).anchor ∈ X.part.phys (X.ord.entry i).book ∧ X.part.IsBooking (X.ord.entry i).book
  pend : ∀ q, MFI.SupportedOn (X.part.phys (X.pend.entry q).base) (X.pend.entry q).op ∧
    (X.pend.entry q).anchor ∈ X.part.phys (X.pend.entry q).book ∧
    X.part.IsBooking (X.pend.entry q).book ∧ X.part.IsBooking (X.pend.entry q).base
  pos : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 →
    MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op ∧
    x ∈ X.part.phys (X.atom j).book ∧ X.part.IsBooking (X.atom j).book ∧
    x ∈ I0 ∧ ∀ c ∈ (X.atom j).book, (X.part.cell c ∩ I0).Nonempty

/-- (J3) width, ordinary records and positive atoms. -/
structure J3 : Prop where
  ord : ∀ i, (X.ord.entry i).book.card ≤ P.s * (X.ord.entry i).grade
  pos : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → (X.atom j).book.card ≤ P.s * p

/-- (J4) floors, ordinary records and positive atoms (the pending clause is per birth rule:
`State.NoPending` for forced births). -/
structure J4 : Prop where
  ord : ∀ i, P.a X.k ≤ (X.ord.entry i).grade
  pos : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → p < P.a X.k

/-- (J5) bare buffer `[CP 07]`: a bare atom not inside `I(Σ_g)` (for pending: `I(B_g)`)
commutes with `F_g`. -/
structure J5 : Prop where
  ord : ∀ j src i, (X.atom j).kind = .bare src →
    ¬ bareSites src ⊆ X.part.phys (X.ord.entry i).book → Commute (X.atom j).op (X.ord.entry i).op
  pend : ∀ j src q, (X.atom j).kind = .bare src →
    ¬ bareSites src ⊆ X.part.phys (X.pend.entry q).base → Commute (X.atom j).op (X.pend.entry q).op

/-- (J6) norm. -/
structure J6 : Prop where
  ord : ∀ i, ‖(X.ord.entry i).op‖ ≤ P.M (X.ord.entry i).weight (X.ord.entry i).grade
  pend : ∀ q, ‖(X.pend.entry q).op‖ ≤ P.M (X.pend.entry q).weight (X.pend.entry q).grade
  pos : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → ‖(X.atom j).op‖ ≤ P.M α p
  table : ∀ j K ρ, (X.atom j).kind = .table K ρ → ‖(X.atom j).op‖ ≤ ρ

/-- (J7) length at promotion. -/
def J7 : Prop :=
  ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → (I0.card : ℝ) ≤ P.Cph * p

/-- (J8) raw reference: every table lies in one cell (booking `{c}`, operator and core in `c`);
per cell the budgets add up to at most `C_ref |c|`. -/
structure J8 : Prop where
  table : ∀ j K ρ, (X.atom j).kind = .table K ρ → ∃ c, (X.atom j).book = {c} ∧
    MFI.SupportedOn (X.part.cell c) (X.atom j).op ∧ K ⊆ X.part.cell c
  budget : ∀ c, ∑ j ∈ Finset.univ.filter (fun j => (X.atom j).IsTable ∧ (X.atom j).book = {c}),
    (X.atom j).raw ≤ P.Cref * (X.part.cell c).card

/-- (J9) replay: `S U H U* S* = D + Σ_𝒢 F + Σ_𝒬 F`, absolutely convergent; atoms diagonal. -/
structure J9 : Prop where
  diag : ∀ j, (X.atom j).op.IsDiag
  sum_ord : Summable fun i => ‖(X.ord.entry i).op‖
  sum_pend : Summable fun q => ‖(X.pend.entry q).op‖
  replay : X.work (boxHam P.γ ω o L) =
    X.D + ∑' i, (X.ord.entry i).op + ∑' q, (X.pend.entry q).op

/-- (J10) inventory, with `D_{k-1} = Dprev k`. The sum over an arbitrary index set is bounded on
every finite subset (equivalent to the `tsum` bound for positive weights). -/
structure J10 : Prop where
  ord : ∀ (y : Fin L) (p : ℕ) (s : Finset X.ord.idx),
    (∀ i ∈ s, (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p) →
    ∑ i ∈ s, (X.ord.entry i).weight ≤ P.Dprev X.k ^ p
  Npos : ∀ y p, X.Npos y p ≤ P.Dprev X.k ^ p
  Nres : ∀ y p, X.Nres y p ≤ P.Cres * (1 + p) ^ 5 * P.Dprev X.k ^ p

/-- **Definition 2.2.** A well-formed state for `H = boxHam (ε^B) ω o L`. -/
structure WellFormed : Prop where
  j0 : J0 ω o X
  j1 : J1 X
  j2 : J2 X
  j3 : J3 P X
  j4 : J4 P X
  j5 : J5 X
  j6 : J6 P X
  j7 : J7 P X
  j8 : J8 P X
  j9 : J9 P ω o X
  j10 : J10 P X

end WF

/-! ## The initial state (Definition 2.4) -/

section Init
variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

/-- The clipped neighbourhood `{i-1, i, i+1}` (as cells of the singleton partition). -/
def nbhd (i : Fin L) : Finset (Fin L) :=
  Finset.univ.filter fun j : Fin L => j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1

/-- **Definition 2.4.** Clock `0`; singletons; `S = U = 1`; all bare atoms; the ledger
`{γ t_i X_i}` with `p = 1`, `α = 1`, anchor `i`, booking the clipped `{i-1, i, i+1}`; `𝒬 = ∅`;
registers `0`. The plus label is a free argument. -/
def init (L : ℕ) (plus : Config L) : State L where
  k := 0
  part := Partition.single L
  isPart := fun _ => false
  gate := fun _ => 1
  U := 1
  plus := plus
  aIdx := Fin L ⊕ Fin (L + 1)
  aFin := inferInstance
  atom := fun j => ⟨bareTerm ω o j, .bare j, (Partition.single L).meeting (bareSites j)⟩
  ord := ⟨Fin L, fun i => ⟨flipTerm P.γ ω o i, 1, i, 1, nbhd i⟩⟩
  pend := ⟨Empty, fun e => e.elim⟩
  Npos := fun _ _ => 0
  Nres := fun _ _ => 0

theorem diag_supported_of_reads {L : ℕ} {S : Finset (Fin L)} (f : Config L → ℂ)
    (h : ∀ s t, (∀ i ∈ S, s i = t i) → f s = f t) : MFI.SupportedOn S (diagonal f) := by
  apply ImbrieModel.CrowdedRun.Entries.support
  constructor
  · intro s t fail
    exact diagonal_apply_ne _ (fun eq => fail (by simp [eq]))
  · intro s t same w
    by_cases eq : s = t
    · subst t; simp only [diagonal_apply_eq]
      apply h
      intro i hi; simp [splice, hi]
    · have ne : splice S s w ≠ splice S t w := by
        intro e
        apply eq; funext i
        by_cases hi : i ∈ S
        · simpa [splice,hi] using congrFun e i
        · exact same i hi
      simp [diagonal_apply_ne _ ne,diagonal_apply_ne _ eq]

theorem leftSpin_congr {L : ℕ} (k : Fin (L+1)) (s t : Config L)
    (h : ∀ i : Fin L, i.val + 1 = k.val → s i = t i) : leftSpin s k = leftSpin t k := by
  induction k using Fin.cases with
  | zero => simp [leftSpin]
  | succ i => simp [leftSpin, h i (by simp)]

theorem rightSpin_congr {L : ℕ} (k : Fin (L+1)) (s t : Config L)
    (h : ∀ i : Fin L, i.val = k.val → s i = t i) : rightSpin s k = rightSpin t k := by
  induction k using Fin.lastCases with
  | last => simp [rightSpin]
  | cast i => simp [rightSpin, h i (by simp)]

theorem mem_bareSites_inr {L : ℕ} (k : Fin (L + 1)) (i : Fin L) :
    i ∈ bareSites (L := L) (.inr k) ↔ i.val + 1 = k.val ∨ i.val = k.val := by
  simp [bareSites]

theorem bareTerm_supported {L : ℕ} (src : Fin L ⊕ Fin (L + 1)) :
    MFI.SupportedOn (bareSites src) (bareTerm ω o src) := by
  cases src with
  | inl i =>
    apply diag_supported_of_reads
    intro s t h
    have : s i = t i := h i (by simp [bareSites])
    simp [this]
  | inr k =>
    apply diag_supported_of_reads
    intro s t h
    have h1 : leftSpin s k = leftSpin t k :=
      leftSpin_congr k s t fun i hi => h i ((mem_bareSites_inr k i).2 (Or.inl hi))
    have h2 : rightSpin s k = rightSpin t k :=
      rightSpin_congr k s t fun i hi => h i ((mem_bareSites_inr k i).2 (Or.inr hi))
    simp [h1, h2]

theorem bareTerm_isHermitian {L : ℕ} (src : Fin L ⊕ Fin (L + 1)) :
    (bareTerm ω o src).IsHermitian := by
  cases src with
  | inl i =>
    unfold bareTerm
    rw [Matrix.isHermitian_diagonal_iff]
    intro s
    exact Complex.conj_ofReal _
  | inr k =>
    unfold bareTerm
    rw [Matrix.isHermitian_diagonal_iff]
    intro s
    exact Complex.conj_ofReal _

theorem bareTerm_isDiag {L : ℕ} (src : Fin L ⊕ Fin (L + 1)) : (bareTerm ω o src).IsDiag := by
  cases src <;> exact Matrix.isDiag_diagonal _

theorem flipTerm_supported {L : ℕ} (γ : ℝ) (i : Fin L) :
    MFI.SupportedOn {i} (flipTerm γ ω o i) := by
  intro j hj Q
  have hji : j ≠ i := by simpa using hj
  unfold flipTerm
  exact Commute.smul_right (Anderson.siteOp_commute hji Q (pauli 0)) _

theorem bareSites_sub_nbhd {L : ℕ} (src : Fin L ⊕ Fin (L + 1)) (i : Fin L)
    (h : i ∈ bareSites src) : bareSites src ⊆ nbhd i := by
  intro j hj
  unfold nbhd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases src with
  | inl a =>
    simp [bareSites] at h hj
    subst h; subst hj; omega
  | inr k =>
    rw [mem_bareSites_inr] at h hj
    omega

theorem card_nbhd_le {L : ℕ} (i : Fin L) : (nbhd i).card ≤ 3 := by
  have : (nbhd i).card ≤ (Finset.range 3).card := by
    apply Finset.card_le_card_of_injOn (fun j : Fin L => j.val + 1 - i.val)
    · intro j hj
      have hj' := Finset.mem_coe.1 hj
      simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro a ha b hb hab
      have ha' := Finset.mem_coe.1 ha
      have hb' := Finset.mem_coe.1 hb
      simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at ha' hb'
      apply Fin.ext
      simp only at hab
      omega
  simpa using this

theorem nbhd_mem_self {L : ℕ} (i : Fin L) : i ∈ nbhd i := by
  simp [nbhd]

theorem phys_single {L : ℕ} (B : Finset (Fin (Partition.single L).n)) :
    (Partition.single L).phys B = B := by
  ext i
  rw [Partition.mem_phys]
  have hc : i ∈ (Partition.single L).cell (⟨i.val, i.isLt⟩ : Fin (Partition.single L).n) := by
    rw [Partition.single_cell]; exact Finset.mem_singleton_self _
  have : (Partition.single L).cellOf i = ⟨i.val, i.isLt⟩ := (Partition.single L).cellOf_eq hc
  rw [this]
  exact Iff.rfl

theorem card_cell_single {L : ℕ} (c : Fin (Partition.single L).n) :
    ((Partition.single L).cell c).card = 1 := by
  rw [Partition.single_cell]; exact Finset.card_singleton _

theorem nbhd_isBooking {L : ℕ} (i : Fin L) : (Partition.single L).IsBooking (nbhd i) := by
  refine ⟨⟨i, nbhd_mem_self i⟩, ?_⟩
  intro a b c ha hb hac hcb
  simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
  have := Fin.le_def.1 hac
  have := Fin.le_def.1 hcb
  omega

theorem init_frame {L : ℕ} (plus : Config L) : (init P ω o L plus).frame = 1 := by
  have : (init P ω o L plus).S = 1 := by
    unfold State.S
    show BHComponents.gates (List.ofFn fun j : Fin L => ((Partition.single L).cell j, (1 : unitaryGroup (Config L) ℂ))) = 1
    unfold BHComponents.gates
    simp [List.map_ofFn, Function.comp_def, List.ofFn_const]
  unfold State.frame
  rw [this]
  show (1 : unitaryGroup (Config L) ℂ) * 1 = 1
  simp

theorem init_work {L : ℕ} (plus : Config L) (H : Op L) : (init P ω o L plus).work H = H := by
  unfold State.work
  rw [init_frame]
  simp [Imbrie.inEigenbasis]

/-- The bare terms sum to the bare diagonal of `boxHam`. -/
theorem sum_bareTerm (L : ℕ) : ∑ j : Fin L ⊕ Fin (L + 1), bareTerm (L := L) ω o j = bareDiagonal ω o L := by
  rw [Fintype.sum_sum_type]
  unfold bareDiagonal bareEnergy bareTerm
  ext s t
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases h : s = t
  · subst h
    simp only [ite_true]
    push_cast
    rfl
  · simp [h]

theorem norm_flipTerm_le {L : ℕ} (γ : ℝ) (hγ : 0 ≤ γ) (hω : AJGood.UnitBox ω) (i : Fin L) :
    ‖flipTerm γ ω o i‖ ≤ γ := by
  unfold flipTerm
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ]
  have h1 : |transverse ω (o + (i.val : ℤ))| ≤ 1 := hω.1 _
  have h2 := MFI.norm_siteOp_pauli_zero_le i
  calc γ * |transverse ω (o + (i.val : ℤ))| * ‖siteOp i (pauli 0)‖ ≤ γ * 1 * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hγ) h2 (norm_nonneg _) (by positivity)
    _ = γ := by ring

theorem init_wellFormed (hP : P.Valid) (ha0 : P.a 0 = 1) (hω : AJGood.UnitBox ω) (L : ℕ) (plus : Config L) :
    WellFormed P ω o (init P ω o L plus) := by
  have hphys : ∀ i : Fin L, (Partition.single L).phys (nbhd i) = nbhd i := fun i =>
    phys_single (nbhd i)
  have hγ : 0 ≤ P.γ := by
    unfold Params.γ; exact Real.rpow_nonneg hP.ε_pos.le _
  have hγΓ : P.γ ≤ P.Γ := by
    unfold Params.γ Params.Γ
    exact Real.rpow_le_rpow_of_exponent_ge hP.ε_pos hP.ε_lt_one.le (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro (i : Fin L)
      exact ⟨flipTerm_isHermitian _ _ _ _, le_rfl, one_pos⟩
    · intro q; exact nomatch q
    · intro (j : Fin L ⊕ Fin (L + 1)); exact bareTerm_isHermitian ω o j
    · intro j src h
      change AtomKind.bare j = AtomKind.bare src at h
      cases h
      exact ⟨rfl, rfl⟩
    · intro (j : Fin L ⊕ Fin (L + 1)) p x α I0 h
      change AtomKind.bare j = AtomKind.pos p x α I0 at h
      cases h
  · refine ⟨?_, ?_⟩
    · intro c j _ Q
      exact Commute.one_right _
    · intro (c : Fin L) _
      refine ⟨?_, rfl⟩
      exact card_cell_single c
  · refine ⟨?_, ?_, ?_⟩
    · intro (i : Fin L)
      refine ⟨?_, ?_, nbhd_isBooking i⟩
      · show MFI.SupportedOn ((Partition.single L).phys (nbhd i)) (flipTerm P.γ ω o i)
        rw [hphys]
        exact (flipTerm_supported ω o _ i).mono (Finset.singleton_subset_iff.2 (nbhd_mem_self i))
      · show i ∈ (Partition.single L).phys (nbhd i)
        rw [hphys]; exact nbhd_mem_self i
    · intro q; exact nomatch q
    · intro (j : Fin L ⊕ Fin (L + 1)) p x α I0 h
      change AtomKind.bare j = AtomKind.pos p x α I0 at h
      cases h
  · refine ⟨?_, ?_⟩
    · intro (i : Fin L)
      have := card_nbhd_le i
      have h3 := hP.three_le_s
      show (nbhd i).card ≤ P.s * 1
      omega
    · intro (j : Fin L ⊕ Fin (L + 1)) p x α I0 h
      change AtomKind.bare j = AtomKind.pos p x α I0 at h
      cases h
  · refine ⟨?_, ?_⟩
    · intro (i : Fin L)
      show P.a 0 ≤ 1
      rw [ha0]
    · intro (j : Fin L ⊕ Fin (L + 1)) p x α I0 h
      change AtomKind.bare j = AtomKind.pos p x α I0 at h
      cases h
  · refine ⟨?_, ?_⟩
    · intro (j : Fin L ⊕ Fin (L + 1)) src (i : Fin L) h hn
      change AtomKind.bare j = AtomKind.bare src at h
      cases h
      apply BoundedMBL.commute_supported_disjoint (bareTerm_supported ω o j)
        (flipTerm_supported ω o P.γ i)
      rw [Finset.disjoint_singleton_right]
      intro hi
      apply hn
      show bareSites j ⊆ (Partition.single L).phys (nbhd i)
      rw [hphys]
      exact bareSites_sub_nbhd j i hi
    · intro (j : Fin L ⊕ Fin (L + 1)) src q; exact nomatch q
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro (i : Fin L)
      show ‖flipTerm P.γ ω o i‖ ≤ P.M 1 1
      unfold Params.M
      rw [one_mul, pow_one]
      exact (norm_flipTerm_le ω o _ hγ hω i).trans hγΓ
    · intro q; exact nomatch q
    · intro (j : Fin L ⊕ Fin (L + 1)) p x α I0 h
      change AtomKind.bare j = AtomKind.pos p x α I0 at h
      cases h
    · intro (j : Fin L ⊕ Fin (L + 1)) K ρ h
      change AtomKind.bare j = AtomKind.table K ρ at h
      cases h
  · intro (j : Fin L ⊕ Fin (L + 1)) p x α I0 h
    change AtomKind.bare j = AtomKind.pos p x α I0 at h
    cases h
  · refine ⟨?_, ?_⟩
    · intro (j : Fin L ⊕ Fin (L + 1)) K ρ h
      change AtomKind.bare j = AtomKind.table K ρ at h
      cases h
    · intro c
      rw [Finset.sum_eq_zero]
      · exact mul_nonneg hP.Cref (Nat.cast_nonneg _)
      · intro j hj
        obtain ⟨K, ρ, h⟩ := (Finset.mem_filter.1 hj).2.1
        change AtomKind.bare j = AtomKind.table K ρ at h
        cases h
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro (j : Fin L ⊕ Fin (L + 1)); exact bareTerm_isDiag ω o j
    · have : Finite (init P ω o L plus).ord.idx := inferInstanceAs (Finite (Fin L))
      exact Summable.of_finite
    · have : Finite (init P ω o L plus).pend.idx := inferInstanceAs (Finite Empty)
      exact Summable.of_finite
    · rw [init_work]
      have e1 : (init P ω o L plus).D = bareDiagonal ω o L := sum_bareTerm ω o L
      have e2 : ∑' q, ((init P ω o L plus).pend.entry q).op = 0 := by
        show ∑' q : Empty, ((init P ω o L plus).pend.entry q).op = 0
        exact tsum_empty
      have e3 : ∑' i, ((init P ω o L plus).ord.entry i).op = ∑ i : Fin L, flipTerm P.γ ω o i :=
        tsum_fintype (L := SummationFilter.unconditional (Fin L)) (fun i : Fin L => flipTerm P.γ ω o i)
      rw [e1, e2, e3, add_zero]
      rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro y p s hs
      have hsub : s ⊆ ({y} : Finset (Fin L)) := fun i hi => Finset.mem_singleton.2 (hs i hi).1
      have h1 : ∀ i ∈ s, ((init P ω o L plus).ord.entry i).weight = 1 := fun _ _ => rfl
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : (s.card : ℝ) ≤ 1 := by
        have := (Finset.card_le_card hsub).trans (Finset.card_singleton y).le
        exact_mod_cast this
      show (s.card : ℝ) ≤ P.Dprev 0 ^ p
      simpa [Params.Dprev] using hc
    · intro y p; show (0:ℝ) ≤ P.Dprev 0 ^ p; simp [Params.Dprev]
    · intro y p
      show (0:ℝ) ≤ P.Cres * (1 + p) ^ 5 * P.Dprev 0 ^ p
      have := hP.Cres
      simp only [Params.Dprev, one_pow, mul_one]
      positivity

theorem init_gradedFinite (L : ℕ) (plus : Config L) : (init P ω o L plus).GradedFinite := by
  intro p
  have : Finite (init P ω o L plus).ord.idx := inferInstanceAs (Finite (Fin L))
  exact Set.toFinite _

theorem init_noPending (L : ℕ) (plus : Config L) : (init P ω o L plus).NoPending :=
  inferInstanceAs (IsEmpty Empty)

end Init

end PX
