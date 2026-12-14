import imbrie.I1FTens
import imbrie.I1FCalc
import imbrie.I1FEmb
import imbrie.I1FEmbZ
import imbrie.I1Gate
import imbrie.I1Herm

/-!
# I1FRun: the interface of the formal run's operator recursion, and W12

The structural half of (I1) (`imbrie/i1_structure.md`, "IS") is a set of statements about the
operator recursion of the formal run `𝔚_{H,μ}` (`imbrie/formal_run.md` 5.2, "FR"), at one sample
and in **physical values** (FR 3.1; IS 3.1: "in the formal run the state *is* the family of physical
values"). This file fixes, as an inductive predicate `Run par : St L → Prop`, exactly what the proofs
of IS 4.2–4.6 and §6 use about that recursion: one constructor per constructor of IS 3.1 (row
"constructor list") and IS 4.6, the completed split `𝒯_k` of FR 5.2, and the births of FR 5.2 / RS G5
with the side conditions that IS 4.1 derives from `Adm` (each one a clause or a consequence of
(A1)–(A5), named in `I1F_log.md` §1). The log gives, field by field, the line of FR/IS/RS each
encodes, and what a model (the concrete formal run of worker F2) has to supply.

Headline proved here: **W12** (`w12`; IS §2 l.59–64, proof IS 4.6): every record is Hermitian,
every generator skew-Hermitian, every atom and table Hermitian, `D^{ph}` Hermitian, `U` unitary.

What is lost against IS: the records and generators are kept as sets of values (W12 and the birth
read nothing else of them); the support of an assigned pending record is a side condition of the
birth (IS 4.4 "(iv) ... supported in `B ∩ Λ` by (G4) and Lemma SUP"), not derived here.
-/

set_option autoImplicit false

noncomputable section

namespace I1FRun

open Matrix MBL I1FTens I1FCalc I1FEmb I1FEmbZ

variable {L : ℕ}

/-! ## The data -/

/-- The fixed real functions of the formal run. -/
structure Params where
  /-- the cutoff `χ` of `f_δ(x) = χ(x/δ)/x` (RS 1.1 step 1), even -/
  cut : ℝ → ℝ
  cut_even : ∀ x, cut (-x) = cut x
  /-- the Fourier transform of `μ_0` (`Ψ_B = ψ(ad K/g)`, FR 5.2 l.488–496, IS 4.4 (P), 4.7) -/
  ψ : ℝ → ℝ
  ψ_even : ∀ x, ψ (-x) = ψ x
  ψ_zero : ψ 0 = 1
  ψ_vanish : ∀ x, 1 ≤ |x| → ψ x = 0
  /-- the gate function `ϑ` (FR 5.2 l.471; IS 4.3 (G)) -/
  ϑ : ℝ → ℝ
  ϑ_zero : ∀ s, 1 / 2 ≤ s → ϑ s = 0
  ϑ_one : ∀ s, s ≤ 1 / 4 → ϑ s = 1

/-- An atom of the reference that is not a table: its physical value, its support (the sites of a
bare atom; for a positive atom `I(Σ) ∩ Λ` of its booking), whether it is bare, and a tag (the name of
the roster: two atoms with the same value and support can have different bookings outside `Λ`, hence
different assignments, RS G5). -/
structure Atom (L : ℕ) where
  val : Op L
  supp : Finset (Fin L)
  bare : Bool
  tag : ℕ

/-- A current core: `B ∩ Λ`, its frozen guard `S ∩ Λ`, its table `K_B^{ph}`, `g_B` and `χ_B`
("fixed at its birth and never recomputed", FR 5.2 l.463). -/
structure Core (L : ℕ) where
  B : Finset (Fin L)
  S : Finset (Fin L)
  K : Op L
  g : ℝ
  χ : ℝ

/-- An item of the reference: an atom or the table of a core. -/
inductive Item (L : ℕ) where
  | atom (a : Atom L)
  | core (c : Core L)

def Item.atom? : Item L → Option (Atom L)
  | .atom a => some a
  | .core _ => none

def Item.core? : Item L → Option (Core L)
  | .atom _ => none
  | .core c => some c

/-- A state: the reference **in order of entry** (a promotion or a birth appends; an assigned
item is removed), the values of every record and every generator created so far, and `U`. -/
structure St (L : ℕ) where
  ref : List (Item L)
  recs : Set (Op L)
  gens : Set (Op L)
  U : Op L

/-- The atoms of the reference, in order of entry. -/
def atoms (s : St L) : List (Atom L) := s.ref.filterMap Item.atom?

/-- The current cores, in order of birth. -/
def cores (s : St L) : List (Core L) := s.ref.filterMap Item.core?

/-- The free sites: in no current core. -/
def free (s : St L) : Finset (Fin L) := Finset.univ.filter fun i => ∀ P ∈ cores s, i ∉ P.B

/-- `D^{ph}`: the sum of the atoms and the tables. -/
def D (s : St L) : Op L := ((atoms s).map Atom.val).sum + ((cores s).map Core.K).sum

/-- A bare atom: `c Π_{i ∈ n} Z_i` (fields `c Z_i`, bonds `c Z_i Z_j`, the scalar bond of `L = 0`). -/
def bareVal (c : ℝ) (n : Finset (Fin L)) : Op L := (c : ℂ) • zprod n

/-- `f_δ(x) = χ(x/δ)/x` (`f_δ(0) = 0`). -/
def fdel (par : Params) (δ x : ℝ) : ℝ := par.cut (x / δ) / x

/-- `T_B = χ_B Ψ_B + (1 − χ_B) τ_B` (FR 5.2 l.488–489). -/
def Tcore (par : Params) (P : Core L) (W : Op L) : Op L :=
  (P.χ : ℂ) • adFun P.K (fun x => (par.ψ (x / P.g) : ℂ)) W + ((1 - P.χ : ℝ) : ℂ) • tau P.B W

/-- `T_{B_r} ∘ ⋯ ∘ T_{B_1}` over a list of cores, the first applied first. -/
def Tlist (par : Params) : List (Core L) → Op L → Op L
  | [], W => W
  | P :: Ps, W => Tlist par Ps (Tcore par P W)

/-- **The split** `𝒯_k = T_{B_r} ∘ ⋯ ∘ T_{B_1} ∘ 𝒵` (FR 5.2 l.510–514), cores in order of birth. -/
def Tmap (par : Params) (s : St L) (W : Op L) : Op L := Tlist par (cores s) (pinch (free s) W)

/-! ## Block forms and the gate -/

/-- **A block form** of `K` over `(B, c)`: `K = Σ_y K^{(y)} ⊗ E_y` with `E` a complete family of
rank-one projectors on `ℋ_c` (FR 5.2 l.475–477 as changed after IS 4.3) and each block resolved
on `ℋ_B`: `K^{(y)} = Σ_a λ_{y,a} F_{y,a}`, `F_{y,·}` rank-one projectors on `ℋ_B`. The label sets
are the configurations of `c` and of `B`: `M = 2^{|c|}` blocks of dimension `d_B = 2^{|B|}`
(FR 5.2 l.481–483). -/
structure BlockForm (B c : Finset (Fin L)) (K : Op L) where
  E : Cfg c → Op L
  F : Cfg c → Cfg B → Op L
  lam : Cfg c → Cfg B → ℝ
  E_atomic : ∀ y, Atomic c (E y)
  E_res : IsRes E
  F_atomic : ∀ y a, Atomic B (F y a)
  F_res : ∀ y, IsRes (F y)
  eq : K = ∑ y, ∑ a, (lam y a : ℂ) • (F y a * E y)

/-- `p_B` with `M = 2^{|(S∖B)∩Λ|}`, `d_B = 2^{|B∩Λ|}` (IS 4.3 (G); FR 5.2). -/
def pGate (B c : Finset (Fin L)) : ℕ := I1Gate.pB (2 ^ c.card) (2 ^ B.card)

/-- **(b8), the gate**: `χ = ϑ(𝖲)` with `𝖲` computed from **every** block form of `K` over
`(B, S ∖ B)` (FR 5.2 l.471–486: "the sum is over any complete family ..."). That a block form
exists is W11 (c); that all give the same `𝖲` is Lemma Ctx. -/
def GateOK (par : Params) (P : Core L) : Prop :=
  ∀ bf : BlockForm P.B (P.S \ P.B) P.K,
    P.χ = par.ϑ (I1Gate.gateSum (pGate P.B (P.S \ P.B)) P.g bf.lam)

/-! ## The birth -/

/-- The data of a recorded birth: `B ∩ Λ`, `S ∩ Λ`, `g_B`, `χ_B`, which atoms are assigned, the
assigned pending records. -/
structure Birth (L : ℕ) where
  B : Finset (Fin L)
  S : Finset (Fin L)
  g : ℝ
  χ : ℝ
  asg : Atom L → Bool
  pend : List (Op L)

namespace Birth
variable (b : Birth L) (s : St L)

/-- The items that stay: unassigned atoms, cores whose frozen guard misses `B`. -/
def keep : Item L → Bool
  | .atom a => !b.asg a
  | .core P => decide (Disjoint P.S b.B)

/-- `K_B^{ph} := Σ_{assigned} Φ` (FR 5.2 l.466): assigned atoms, the tables with `S_τ ∩ B ≠ ∅`
(RS G5 (iii)), the assigned pending records. -/
def K : Op L :=
  (((atoms s).filter b.asg).map Atom.val).sum +
    (((cores s).filter fun P => !decide (Disjoint P.S b.B)).map Core.K).sum + b.pend.sum

/-- The new core. -/
def core : Core L := ⟨b.B, b.S, b.K s, b.g, b.χ⟩

/-- The state after the birth: no operator changes (FR 5.2 l.497–508); the assigned items leave
the reference, the table of `B` enters it. -/
def apply : St L := { s with ref := s.ref.filter b.keep ++ [.core (b.core s)] }

/-- **The side conditions of a birth** (each a clause of `Adm` or derived from it in IS 4.1;
`I1F_log.md` §1.3). -/
structure OK (par : Params) : Prop where
  /-- (b1) `B ⊆ S`, `B ∩ Λ ≠ ∅` (FR Def. 2.1) -/
  sub : b.B ⊆ b.S
  ne : b.B.Nonempty
  /-- (b2) `g_B > 0` ((A3) on `𝔇_μ`) -/
  g_pos : 0 < b.g
  /-- (b3) (G2) = A2b, and (A2): a table whose guard meets `B` has its core in `B`, its guard in `S` -/
  absorbed : ∀ P ∈ cores s, ¬ Disjoint P.S b.B → P.B ⊆ b.B ∧ P.S ⊆ b.S
  /-- (b4) (G1), (G3) (i): another guard lies in `S ∖ B` or misses `S` -/
  surviving : ∀ P ∈ cores s, Disjoint P.S b.B → P.S ⊆ b.S \ b.B ∨ Disjoint P.S b.S
  /-- (b5) (A2): an assigned atom lies in `S` -/
  asg_in : ∀ a ∈ atoms s, b.asg a = true → a.supp ⊆ b.S
  /-- (b6) RS G5: an unassigned atom misses `B` -/
  unasg_out : ∀ a ∈ atoms s, b.asg a = false → Disjoint a.supp b.B
  /-- (b7) (G4) with Lemma SUP (i): the assigned pending records are records, supported in `B` -/
  pend : ∀ R ∈ b.pend, R ∈ s.recs ∧ Loc b.B R
  /-- (b8) the gate -/
  gate : GateOK par (b.core s)

end Birth

/-! ## The recursion -/

/-- **The formal run's operator recursion** (FR 5.2; IS 3.1 "constructor list", 4.4, 4.6). The
order of constructors is free (more runs than the rule has); every theorem is proved for all. -/
inductive Run (par : Params) : St L → Prop
  /-- the bare reference: `c Π_{i∈n} Z_i` (IS 4.4 (I0)) -/
  | init (bs : List (ℝ × Finset (Fin L))) :
      Run par ⟨bs.map (fun x => .atom ⟨bareVal x.1 x.2, x.2, true, 0⟩), ∅, ∅, 1⟩
  /-- a letter `γ Γ_k X_k` (RS 1.3.1, (π1)) -/
  | letter {s : St L} (h : Run par s) (k : Fin L) (c : ℝ) :
      Run par { s with recs := insert ((c : ℂ) • Xs k) s.recs }
  /-- an inverse `f_δ(ad D^{ph})(W)` (prefix inverse `f_δ(ad E_0)c`; W4 `A_g = f_δ(ad D^{ph}) g^{off}`) -/
  | inverse {s : St L} (h : Run par s) {W : Op L} (hW : W ∈ s.recs) (δ : ℝ) :
      Run par { s with gens := insert (adFun (D s) (fun x => (fdel par δ x : ℂ)) W) s.gens }
  /-- a switch `c − χ(ad D/δ)c` ((π2)) -/
  | switch {s : St L} (h : Run par s) {W : Op L} (hW : W ∈ s.recs) (δ : ℝ) :
      Run par { s with recs := insert (W - adFun (D s) (fun x => (par.cut (x / δ) : ℂ)) W) s.recs }
  /-- a word `κ [A, F]` (prefix words, transports (π3), W10, W10′; nested: iterate) -/
  | word {s : St L} (h : Run par s) {A F : Op L} (hA : A ∈ s.gens) (hF : F ∈ s.recs) (κ : ℝ) :
      Run par { s with recs := insert ((κ : ℂ) • (A * F - F * A)) s.recs }
  /-- the split `𝒯_k(Φ)`, `Φ − 𝒯_k(Φ)` (FR 5.2; IS 4.4 "Split") -/
  | split {s : St L} (h : Run par s) {W : Op L} (hW : W ∈ s.recs) :
      Run par { s with recs := insert (Tmap par s W) (insert (W - Tmap par s W) s.recs) }
  /-- a shell `(V − V^*)/2` ((Sh4): S W5 (iii)) -/
  | shell {s : St L} (h : Run par s) (V : Op L) :
      Run par { s with gens := insert ((1 / 2 : ℂ) • (V - star V)) s.gens }
  /-- a cap `c A` (W7) -/
  | cap {s : St L} (h : Run par s) {A : Op L} (hA : A ∈ s.gens) (c : ℝ) :
      Run par { s with gens := insert ((c : ℂ) • A) s.gens }
  /-- a sum of generators (`Â_g = Σ_t Â_t`) -/
  | gsum {s : St L} (h : Run par s) {A A' : Op L} (hA : A ∈ s.gens) (hA' : A' ∈ s.gens) :
      Run par { s with gens := insert (A + A') s.gens }
  /-- a residual `W + [A, D^{ph}]` (W8) -/
  | resid {s : St L} (h : Run par s) {W A : Op L} (hW : W ∈ s.recs) (hA : A ∈ s.gens) :
      Run par { s with recs := insert (W + (A * D s - D s * A)) s.recs }
  /-- the weak frame `U ← e^{A} U` (FR Lemma F (iii), last row) -/
  | rot {s : St L} (h : Run par s) {A : Op L} (hA : A ∈ s.gens) :
      Run par { s with U := NormedSpace.exp A * s.U }
  /-- a promotion of `𝒯_k(Φ)` with support `X`, a union of cells: every current guard lies in `X`
  or misses it (W11; end of the prefix; IS 4.4 l.478–480, Lemma T-sup) -/
  | promote {s : St L} (h : Run par s) {W : Op L} (hW : W ∈ s.recs) (X : Finset (Fin L))
      (hX : Loc X W) (hcell : ∀ P ∈ cores s, P.S ⊆ X ∨ Disjoint P.S X) (tag : ℕ) :
      Run par { s with ref := s.ref ++ [.atom ⟨Tmap par s W, X, false, tag⟩] }
  /-- a recorded birth (FR 5.2 "at a recorded birth", (f2); RS G5; IS 4.4 "Strong step") -/
  | birth {s : St L} (h : Run par s) (b : Birth L) (hb : b.OK s par) : Run par (b.apply s)

/-! ## List bookkeeping -/

theorem atoms_append_atom (s : St L) (a : Atom L) :
    atoms { s with ref := s.ref ++ [.atom a] } = atoms s ++ [a] := by
  simp [atoms, List.filterMap_append, Item.atom?]

theorem cores_append_atom (s : St L) (a : Atom L) :
    cores { s with ref := s.ref ++ [.atom a] } = cores s := by
  simp [cores, List.filterMap_append, Item.core?]

theorem filterMap_atom_filter (l : List (Item L)) (b : Birth L) :
    (l.filter b.keep).filterMap Item.atom? =
      (l.filterMap Item.atom?).filter (fun a => !b.asg a) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | atom a =>
      cases hb : b.asg a <;> simp [Birth.keep, hb, ih, Item.atom?]
    | core P =>
      by_cases h : Disjoint P.S b.B <;>
        simp [List.filterMap_cons, Birth.keep, h, ih, Item.atom?]

theorem filterMap_core_filter (l : List (Item L)) (b : Birth L) :
    (l.filter b.keep).filterMap Item.core? =
      (l.filterMap Item.core?).filter fun P => decide (Disjoint P.S b.B) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | atom a =>
      cases hb : b.asg a <;> simp [List.filterMap_cons, Birth.keep, hb, ih, Item.core?]
    | core P =>
      by_cases h : Disjoint P.S b.B <;> simp [Birth.keep, h, ih, Item.core?]

theorem atoms_apply (b : Birth L) (s : St L) :
    atoms (b.apply s) = (atoms s).filter (fun a => !b.asg a) := by
  simp [atoms, Birth.apply, List.filterMap_append, filterMap_atom_filter, Item.atom?]

theorem cores_apply (b : Birth L) (s : St L) :
    cores (b.apply s) = (cores s).filter (fun P => decide (Disjoint P.S b.B)) ++ [b.core s] := by
  simp [cores, Birth.apply, List.filterMap_append, filterMap_core_filter, Item.core?]

/-! ## W12 -/

theorem herm_list_sum {α : Type*} (l : List α) (f : α → Op L) (h : ∀ x ∈ l, star (f x) = f x) :
    star (l.map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, star_add, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem x hy)]

theorem herm_sum_list (l : List (Op L)) (h : ∀ x ∈ l, star x = x) : star l.sum = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, star_add, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem x hy)]

theorem adFun_herm_even (K : Op L) (f : ℝ → ℝ) (hf : ∀ x, f (-x) = f x) {X : Op L}
    (hX : star X = X) : star (adFun K (fun x => (f x : ℂ)) X) = adFun K (fun x => (f x : ℂ)) X := by
  unfold adFun
  split_ifs with hK
  · rw [star_calcR_even (fun a => colQ_star _ a) _ f hf, hX]
  · exact star_zero _

theorem adFun_skew_odd (K : Op L) (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) {X : Op L}
    (hX : star X = X) : star (adFun K (fun x => (f x : ℂ)) X) = -adFun K (fun x => (f x : ℂ)) X := by
  unfold adFun
  split_ifs with hK
  · rw [star_calcR_odd (fun a => colQ_star _ a) _ f hf, hX]
  · rw [star_zero, neg_zero]

theorem herm_ofReal_smul {c : ℝ} {X : Op L} (hX : star X = X) : star ((c : ℂ) • X) = (c : ℂ) • X := by
  rw [star_smul, hX, Complex.star_def, Complex.conj_ofReal]

theorem herm_sub {A B : Op L} (hA : star A = A) (hB : star B = B) : star (A - B) = A - B := by
  rw [star_sub, hA, hB]

theorem herm_add {A B : Op L} (hA : star A = A) (hB : star B = B) : star (A + B) = A + B := by
  rw [star_add, hA, hB]

theorem Tcore_herm (par : Params) (P : Core L) {W : Op L} (hW : star W = W) :
    star (Tcore par P W) = Tcore par P W := by
  unfold Tcore
  refine herm_add (herm_ofReal_smul (adFun_herm_even P.K (fun x => par.ψ (x / P.g))
      (fun x => by simp only [neg_div, par.ψ_even]) hW)) (herm_ofReal_smul ?_)
  rw [star_eq_conjTranspose, ← tau_conjTranspose, ← star_eq_conjTranspose, hW]

theorem Tlist_herm (par : Params) (Ps : List (Core L)) {W : Op L} (hW : star W = W) :
    star (Tlist par Ps W) = Tlist par Ps W := by
  induction Ps generalizing W with
  | nil => exact hW
  | cons P Ps ih => exact ih (Tcore_herm par P hW)

theorem Tmap_herm (par : Params) (s : St L) {W : Op L} (hW : star W = W) :
    star (Tmap par s W) = Tmap par s W := by
  refine Tlist_herm par _ ?_
  rw [star_eq_conjTranspose, ← pinch_conjTranspose, ← star_eq_conjTranspose, hW]

theorem bareVal_herm (c : ℝ) (n : Finset (Fin L)) : star (bareVal c n) = bareVal c n :=
  herm_ofReal_smul (zprod_star n)

/-- The invariant of W12, in `star` form. -/
structure HermInv (s : St L) : Prop where
  recs : ∀ F ∈ s.recs, star F = F
  gens : ∀ A ∈ s.gens, star A = -A
  atoms : ∀ a ∈ atoms s, star a.val = a.val
  cores : ∀ P ∈ cores s, star P.K = P.K
  U : s.U ∈ unitaryGroup (Config L) ℂ

theorem HermInv.D_herm {s : St L} (h : HermInv s) : star (I1FRun.D s) = I1FRun.D s := by
  unfold I1FRun.D
  rw [star_add, herm_list_sum _ _ h.atoms, herm_list_sum _ _ h.cores]

theorem herm_commutator {A F : Op L} (hA : star A = -A) (hF : star F = F) :
    star (A * F - F * A) = A * F - F * A := by
  rw [star_sub, star_mul, star_mul, hA, hF, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub]

theorem hermInv_run {par : Params} {s : St L} (h : Run par s) : HermInv s := by
  induction h with
  | init bs =>
    refine ⟨fun F hF => absurd hF (Set.notMem_empty F), fun A hA => absurd hA (Set.notMem_empty A),
      ?_, ?_, one_mem _⟩
    · intro a ha
      simp only [atoms, List.filterMap_map, List.mem_filterMap, Function.comp_apply, Item.atom?,
        Option.some.injEq] at ha
      obtain ⟨x, _, rfl⟩ := ha
      exact bareVal_herm _ _
    · intro P hP
      simp [cores, Item.core?] at hP
  | letter h k c ih =>
    refine ⟨?_, ih.gens, ih.atoms, ih.cores, ih.U⟩
    intro F hF
    rcases hF with rfl | hF
    · exact herm_ofReal_smul (Xs_isHermitian k)
    · exact ih.recs F hF
  | inverse h hW δ ih =>
    refine ⟨ih.recs, ?_, ih.atoms, ih.cores, ih.U⟩
    intro A hA
    rcases hA with rfl | hA
    · exact adFun_skew_odd _ (fdel par δ) (fun x => I1Herm.fdelta_odd par.cut par.cut_even δ x)
        (ih.recs _ hW)
    · exact ih.gens A hA
  | switch h hW δ ih =>
    refine ⟨?_, ih.gens, ih.atoms, ih.cores, ih.U⟩
    intro F hF
    rcases hF with rfl | hF
    · exact herm_sub (ih.recs _ hW) (adFun_herm_even _ (fun x => par.cut (x / δ))
        (fun x => by simp only [neg_div, par.cut_even]) (ih.recs _ hW))
    · exact ih.recs F hF
  | word h hA hF κ ih =>
    refine ⟨?_, ih.gens, ih.atoms, ih.cores, ih.U⟩
    intro G hG
    rcases hG with rfl | hG
    · exact herm_ofReal_smul (herm_commutator (ih.gens _ hA) (ih.recs _ hF))
    · exact ih.recs G hG
  | split h hW ih =>
    refine ⟨?_, ih.gens, ih.atoms, ih.cores, ih.U⟩
    intro G hG
    rcases hG with rfl | rfl | hG
    · exact Tmap_herm _ _ (ih.recs _ hW)
    · exact herm_sub (ih.recs _ hW) (Tmap_herm _ _ (ih.recs _ hW))
    · exact ih.recs G hG
  | shell h V ih =>
    refine ⟨ih.recs, ?_, ih.atoms, ih.cores, ih.U⟩
    intro A hA
    rcases hA with rfl | hA
    · rw [star_smul, star_sub, star_star, ← neg_sub, smul_neg]
      congr 1
      simp
    · exact ih.gens A hA
  | cap h hA c ih =>
    refine ⟨ih.recs, ?_, ih.atoms, ih.cores, ih.U⟩
    intro B hB
    rcases hB with rfl | hB
    · rw [star_smul, ih.gens _ hA, Complex.star_def, Complex.conj_ofReal, smul_neg]
    · exact ih.gens B hB
  | gsum h hA hA' ih =>
    refine ⟨ih.recs, ?_, ih.atoms, ih.cores, ih.U⟩
    intro B hB
    rcases hB with rfl | hB
    · rw [star_add, ih.gens _ hA, ih.gens _ hA', neg_add]
    · exact ih.gens B hB
  | resid h hW hA ih =>
    refine ⟨?_, ih.gens, ih.atoms, ih.cores, ih.U⟩
    intro G hG
    rcases hG with rfl | hG
    · exact herm_add (ih.recs _ hW) (herm_commutator (ih.gens _ hA) ih.D_herm)
    · exact ih.recs G hG
  | @rot s h A hA ih =>
    refine ⟨ih.recs, ih.gens, ih.atoms, ih.cores, ?_⟩
    have hA' : Aᴴ = -A := by rw [← star_eq_conjTranspose]; exact ih.gens _ hA
    exact mul_mem (I1Herm.exp_skew_unitary hA') ih.U
  | promote h hW X hX hcell tag ih =>
    refine ⟨ih.recs, ih.gens, ?_, ?_, ih.U⟩
    · intro a ha
      rw [atoms_append_atom, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact ih.atoms a ha
      · exact Tmap_herm _ _ (ih.recs _ hW)
    · intro P hP
      rw [cores_append_atom] at hP
      exact ih.cores P hP
  | birth h b hb ih =>
    refine ⟨ih.recs, ih.gens, ?_, ?_, ih.U⟩
    · intro a ha
      rw [atoms_apply, List.mem_filter] at ha
      exact ih.atoms a ha.1
    · intro P hP
      rw [cores_apply, List.mem_append, List.mem_singleton] at hP
      rcases hP with hP | rfl
      · exact ih.cores P (List.mem_filter.mp hP).1
      · show star (b.K _) = b.K _
        unfold Birth.K
        rw [star_add, star_add,
          herm_list_sum _ _ fun a ha => ih.atoms a (List.mem_filter.mp ha).1,
          herm_list_sum _ _ fun P hP => ih.cores P (List.mem_filter.mp hP).1]
        congr 1
        exact herm_sum_list _ fun R hR => ih.recs R (hb.pend R hR).1

/-- **W12 (Hermiticity; `i1_structure.md` §2 l.59–64, proof 4.6).** Along every run: every record
is Hermitian, every generator skew-Hermitian, every atom and every table Hermitian, the reference
`D^{ph}` Hermitian, and `U` unitary. -/
theorem w12 {par : Params} {s : St L} (h : Run par s) :
    (∀ F ∈ s.recs, F.IsHermitian) ∧ (∀ A ∈ s.gens, Aᴴ = -A) ∧
      (∀ a ∈ atoms s, a.val.IsHermitian) ∧ (∀ P ∈ cores s, P.K.IsHermitian) ∧
      (D s).IsHermitian ∧ s.U ∈ unitaryGroup (Config L) ℂ := by
  have hi := hermInv_run h
  exact ⟨fun F hF => hi.recs F hF, fun A hA => hi.gens A hA, fun a ha => hi.atoms a ha,
    fun P hP => hi.cores P hP, hi.D_herm, hi.U⟩

end I1FRun
