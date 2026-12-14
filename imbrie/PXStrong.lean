import imbrie.PXWeak
import imbrie.PXCountDefs

/-! # PX · the abstract strong step (spec §4, Definition 4.1)

`StrongData I`: what a strong step returns on an intermediate state `I` (`Inter`, the output of
the weak pass): a partition `𝒫′`, cell unitaries `T_{c′}`, new tables (cell, core), and the
assignment of atoms and pending records to tables (each item to at most one table: an `Option`).
`IsStrong`: the clauses (S1)–(S4), (S6), (S8) as fields. (S5) and (S9) are the definition of the
output state `StrongData.out` (carry, rebook, clock `k+1`); the budget of (S8) is Definition 2.3
(`StrongData.rho`). (S7) is not a field (decision D6 of the work order): as written it is a
tautology for pending records and, for ordinary records, the floor `b_k` of `𝒢^w`, a property of
the weak pass (spec 6.20), frozen as a lemma. `Clears`: every pending record is assigned
(forced births: `𝒬′ = ∅`).

`trivialStep`: same partition, `T = 1`, no table; it is a strong step whenever no word of `𝒢^w`
has a pending seed (`trivial_isStrong`), in particular when the seed set is empty. -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX

open MBL Matrix ImbrieModel

/-- Carry a record through a strong step: conjugate by `T`, rebook (S5). -/
def Record.carry {L : ℕ} (Pt Q : Partition L) (T : Op L) (g : Record L Pt.n) : Record L Q.n :=
  { g with op := T * g.op * star T, book := Pt.rebook Q g.book }

/-- Carry a pending record: conjugate, rebook booking and base (S5). -/
def PRecord.carry {L : ℕ} (Pt Q : Partition L) (T : Op L) (g : PRecord L Pt.n) : PRecord L Q.n :=
  ⟨g.toRecord.carry Pt Q T, Pt.rebook Q g.base⟩

/-- The data returned by a strong step (Definition 4.1). -/
structure StrongData {L : ℕ} (I : Inter L) where
  /-- `𝒫′`. -/
  part : Partition L
  isPart : Fin part.n → Bool
  /-- `T_{c′}`. -/
  T : Fin part.n → unitaryGroup (Config L) ℂ
  /-- the plus label after the step (free). -/
  plus : Config L
  /-- the new tables. -/
  tIdx : Type
  tFin : Fintype tIdx
  tCell : tIdx → Fin part.n
  tCore : tIdx → Finset (Fin L)
  /-- `Asg` on atoms and on pending records. -/
  asgA : I.st.aIdx → Option tIdx
  asgQ : I.st.pend.idx → Option tIdx

attribute [instance] StrongData.tFin

namespace StrongData
variable {L : ℕ} {I : Inter L} (s : StrongData I)

/-- `T = ∏_{c′} T_{c′}`. -/
def Tall : unitaryGroup (Config L) ℂ := BHComponents.gates (s.part.parts s.T)

/-- `A_τ`: the sum of the items assigned to `τ`. -/
def Atab (τ : s.tIdx) : Op L :=
  (∑ j ∈ univ.filter (fun j => s.asgA j = some τ), (I.st.atom j).op) +
    ∑' q, if s.asgQ q = some τ then (I.st.pend.entry q).op else 0

/-- `F_τ = T A_τ T*`. -/
def Ftab (τ : s.tIdx) : Op L := (s.Tall : Op L) * s.Atab τ * star (s.Tall : Op L)

/-- **Definition 2.3.** `ρ_τ`: raw budgets of the assigned atoms (norm, or budget of an old
table) plus norms of the assigned pending records. -/
def rho (τ : s.tIdx) : ℝ :=
  (∑ j ∈ univ.filter (fun j => s.asgA j = some τ), (I.st.atom j).raw) +
    ∑' q, if s.asgQ q = some τ then ‖(I.st.pend.entry q).op‖ else 0

/-- The old gates inside a new cell, in cell order. -/
def oldGates (c' : Fin s.part.n) : unitaryGroup (Config L) ℂ :=
  (((List.finRange I.st.part.n).filter fun c => I.st.part.cell c ⊆ s.part.cell c').map
    I.st.gate).prod

/-- **The output state** (S5, S9): `S′ = T S` cell by cell, `U` unchanged, unassigned atoms
rebooked, new tables, `𝒢′ = T 𝒢^w T*` rebooked, `𝒬′` the unassigned pending records carried. -/
def out : State L where
  k := I.st.k + 1
  part := s.part
  isPart := s.isPart
  gate := fun c' => s.T c' * s.oldGates c'
  U := I.st.U
  plus := s.plus
  aIdx := {j // s.asgA j = none} ⊕ s.tIdx
  aFin := inferInstance
  atom
    | .inl j => (I.st.atom j.1).rebook I.st.part s.part
    | .inr τ => ⟨s.Ftab τ, .table (s.tCore τ) (s.rho τ), {s.tCell τ}⟩
  ord := ⟨I.st.ord.idx, fun i => (I.st.ord.entry i).carry I.st.part s.part s.Tall⟩
  pend := ⟨{q // s.asgQ q = none}, fun q => (I.st.pend.entry q.1).carry I.st.part s.part s.Tall⟩
  Npos := I.st.Npos
  Nres := I.st.Nres

/-- Every pending record is assigned: `𝒬′ = ∅` (forced births). -/
def Clears : Prop := ∀ q, (s.asgQ q).isSome

end StrongData

/-- **Definition 4.1**, clauses (S1)–(S4), (S6), (S8). -/
structure IsStrong {L : ℕ} {I : Inter L} (s : StrongData I) : Prop where
  /-- (S1) coarsening. -/
  coarsen : I.st.part.Refines s.part
  /-- (S2) product: `T_{c′}` supported on `c′`; `T_{c′} = 1` on an unchanged cell without a new
  table. -/
  T_supp : ∀ c', MFI.SupportedOn (s.part.cell c') (s.T c').val
  T_one : ∀ c', (∃ c, I.st.part.cell c = s.part.cell c') → (∀ τ, s.tCell τ ≠ c') → s.T c' = 1
  /-- (S3) tables: `A_τ` Hermitian, `T A_τ T*` diagonal and supported on `c_τ`; core in `c_τ`. -/
  herm : ∀ τ, (s.Atab τ).IsHermitian
  diag : ∀ τ, (s.Ftab τ).IsDiag
  supp : ∀ τ, MFI.SupportedOn (s.part.cell (s.tCell τ)) (s.Ftab τ)
  core : ∀ τ, s.tCore τ ⊆ s.part.cell (s.tCell τ)
  /-- (S4) `T` commutes with every unassigned atom. -/
  comm : ∀ j, s.asgA j = none → Commute (s.Tall : Op L) (I.st.atom j).op
  /-- (S6) the base of a pending seed of a word lies in one new cell. -/
  seedBase : ∀ i R, I.wordSeed i = some R →
    ∃ c', I.st.part.phys (I.st.pend.entry R).base ⊆ s.part.cell c'
  /-- (S8) location: an assigned atom's booking meets `c_τ`; an assigned pending record has its
  base inside `c_τ`. -/
  locA : ∀ j τ, s.asgA j = some τ →
    (I.st.part.phys (I.st.atom j).book ∩ s.part.cell (s.tCell τ)).Nonempty
  locQ : ∀ q τ, s.asgQ q = some τ → I.st.part.phys (I.st.pend.entry q).base ⊆ s.part.cell (s.tCell τ)

/-! ## Intermediate invariants (the hypothesis of Definition 4.1) -/

section InterWF
variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ) (I : Inter L)

/-- "Well formed except (J3), (J4) for `𝒬^w` and its descendants" (Definition 4.1), for the
intermediate state at clock `k` (not yet advanced): (J3) for ordinary records without a pending
seed and for positive atoms; (J4) with the next floor: ordinary grades `≥ b_k`, positive grades
`< b_k` (this pass's promotions have grade in `[a_k, b_k)`). (J10) is replaced by T3 per pass. -/
structure InterWF : Prop where
  j0 : J0 ω o I.st
  j1 : J1 I.st
  j2 : J2 I.st
  j3ord : ∀ i, I.wordSeed i = none → (I.st.ord.entry i).book.card ≤ P.s * (I.st.ord.entry i).grade
  j3pos : ∀ j p x α I0, (I.st.atom j).kind = .pos p x α I0 → (I.st.atom j).book.card ≤ P.s * p
  j4ord : ∀ i, P.b I.st.k ≤ (I.st.ord.entry i).grade
  j4pos : ∀ j p x α I0, (I.st.atom j).kind = .pos p x α I0 → p < P.b I.st.k
  j5 : J5 I.st
  j6 : J6 P I.st
  j7 : J7 P I.st
  j8 : J8 P I.st
  j9 : J9 P ω o I.st

end InterWF

/-! ## Runs -/

/-- **A run** (spec §5): Definition 2.4, then at every clock a weak pass followed by a strong step
satisfying (S1)–(S4), (S6), (S8) that leaves `𝒬′ = ∅` (`Clears`; spec §5 for T3–T6). -/
structure Run (P : Params) (ω : Disorder) (o : ℤ) (L : ℕ) where
  plus : Config L
  st : ℕ → State L
  step : ∀ k, StrongData (Weak.out P (st k))
  init : st 0 = init P ω o L plus
  next : ∀ k, st (k + 1) = (step k).out
  strong : ∀ k, IsStrong (step k)
  clears : ∀ k, (step k).Clears

/-! ## Constants of §9 that are not rule parameters -/

namespace Params
variable (P : Params)

/-- `Λᶜ = Σ_k log(e a′_k)/a′_k` (crowding amendment (Sch); `= Λ` of the spec at `k_c = ⊤`). -/
def Λ : ℝ := ∑' k, Real.log (Real.exp 1 * P.ashell k) / P.ashell k
/-- `q_* = D_* Γ`, `D_* = exp(C_invt Λ)`. -/
def qstar : ℝ := Real.exp (P.Cinvt * P.Λ) * P.Γ
/-- `K_e`: the shell multiplicity of T2(e) (decision D7: `3 s²`). -/
def Ke : ℝ := 3 * (P.s : ℝ) ^ 2
/-- `Ξ(θ) = Σ_{j₁,j₂ ≥ 0} (1+j₁+j₂)^5 θ^{j₁+j₂}`. -/
def Ξ (θ : ℝ) : ℝ := ∑' j : ℕ × ℕ, (1 + j.1 + j.2 : ℝ) ^ 5 * θ ^ (j.1 + j.2)
/-- `σ_5(θ) = Σ_{n ≥ 1} (1+n)^5 θ^n`. -/
def σ5 (θ : ℝ) : ℝ := ∑' n : ℕ, (2 + n : ℝ) ^ 5 * θ ^ (n + 1)
/-- `c_+(θ) = Σ_{j ≥ 1} (1 + 2 C_ph j) θ^j`. -/
def cplus (θ : ℝ) : ℝ := ∑' j : ℕ, (1 + 2 * P.Cph * (j + 1)) * θ ^ (j + 1)
/-- `Y = 2 K_sh K_e C_ph^3 Ξ`. -/
def Y (θ : ℝ) : ℝ := 2 * P.Ksh * P.Ke * P.Cph ^ 3 * Ξ θ
/-- `δ_k(L) = 2 L q_*^{a_k}/(1 - q_*)` (T4(b)). -/
def δk (L k : ℕ) : ℝ := 2 * L * P.qstar ^ P.a k / (1 - P.qstar)
/-- The crowding factor of the shell inventory (amendment 3.3, `P_shᶜ = c_2(θ_0) P_sh` with
`c_2(θ_0) ≤ 2` for `θ_0 ≤ 1/100`): `1` without crowding, `2` with. -/
def cfac : ℝ := if P.kc = ⊤ then 1 else 2
/-- The `θ` of the crowded shell inventory (amendment 3.3.1, `D_{k-1} δ_aux ≤ θ`): `0` without
crowding (no reserve is used), `θ_0` with. -/
def θc (θ0 : ℝ) : ℝ := if P.kc = ⊤ then 0 else θ0

/-- The smallness conditions of spec §9 used by T1(J6, J8), T3, T4, as inequalities on the
parameters: `θ_0 ≤ 1/100`, the two closing conditions 6.42 and 6.44 (which (C-res) makes
solvable), `Λᶜ < ∞` (Sch), and `q_* ≤ θ_0`; with crowding (`k_c ≠ ⊤`) also (C-aux)
`D_* δ_aux ≤ θ_0` (amendment 3.3) and (C-lo) `C_lo ≤ 16 C_res` (amendment 3.1 (J6)). -/
structure Small (θ0 : ℝ) : Prop where
  θ_pos : 0 < θ0
  θ_le : θ0 ≤ 1 / 100
  res : 2 + P.Y θ0 * (3 + P.cplus θ0 + P.Cref) ≤ P.Cres
  ref : 3 + P.cplus θ0 + P.Cres * σ5 θ0 ≤ P.Cref
  Λ_summable : Summable fun k => Real.log (Real.exp 1 * P.ashell k) / P.ashell k
  q : P.qstar ≤ θ0
  /-- (C-aux) `D_* δ_aux ≤ θ_0`. -/
  aux : P.kc ≠ ⊤ → Real.exp (P.Cinvt * P.Λ) * P.δaux ≤ θ0
  /-- (C-lo) `C_lo ≤ 16 C_res`, `C_lo` the Schur cost of the low-frequency filter `1 - χ`. -/
  lo : P.kc ≠ ⊤ → AHMultiplier.cost (AHMultiplier.residualBump P.χ) ≤ 16 * P.Cres

end Params

/-- The parameters agree with the constants of `PXCount` (spec §9: `K_e = 3 s²` here, decision
D7), and `C_invt` is at least the inventory exponent of 6.26 computed with `P_shᶜ = cfac · P_sh`
(amendment 3.3; at `k_c = ⊤`, `K.crowd 1 = K`). -/
def Params.Compat (P : Params) (K : Count.Consts) : Prop :=
  K.s = P.s ∧ (K.Cph : ℝ) = P.Cph ∧ K.Ksh = P.Ksh ∧ K.Cres = P.Cres ∧ (K.Ke : ℝ) = P.Ke ∧
    Count.Cinvt (K.crowd P.cfac) ≤ P.Cinvt

/-! ## The trivial instance -/

section Trivial
variable {L : ℕ} (I : Inter L)

/-- Same partition, `T = 1`, no table, nothing assigned. -/
def trivialStep : StrongData I where
  part := I.st.part
  isPart := I.st.isPart
  T := fun _ => 1
  plus := I.st.plus
  tIdx := Empty
  tFin := inferInstance
  tCell := fun e => e.elim
  tCore := fun e => e.elim
  asgA := fun _ => none
  asgQ := fun _ => none

theorem gates_one (Pt : Partition L) :
    BHComponents.gates (Pt.parts fun _ => (1 : unitaryGroup (Config L) ℂ)) = 1 := by
  simp only [BHComponents.gates, Partition.parts, List.map_ofFn]
  rw [show (Prod.snd ∘ fun j => (Pt.cell j, (1 : unitaryGroup (Config L) ℂ))) = fun _ => 1 from rfl,
    List.ofFn_const, List.prod_replicate, one_pow]

/-- **The interface is inhabited**: the trivial step satisfies (S1)–(S4), (S6), (S8) whenever no
ordinary record of `𝒢^w` has a pending seed. -/
theorem trivial_isStrong (h : ∀ i, I.wordSeed i = none) : IsStrong (trivialStep I) where
  coarsen := Partition.Refines.refl _
  T_supp := fun _ _ _ _ => Commute.one_right _
  T_one := fun _ _ _ => rfl
  herm := fun τ => τ.elim
  diag := fun τ => τ.elim
  supp := fun τ => τ.elim
  core := fun τ => τ.elim
  comm := fun j _ => by
    show Commute ((BHComponents.gates (I.st.part.parts fun _ => 1) : unitaryGroup _ ℂ) : Op L) _
    rw [gates_one]; exact Commute.one_left _
  seedBase := fun i R hR => by rw [h i] at hR; exact absurd hR (by simp)
  locA := fun _ _ h => by simp [trivialStep] at h
  locQ := fun _ _ h => by simp [trivialStep] at h

end Trivial

/-- For the weak pass, no word has a pending seed when the seed set is empty. -/
theorem Weak.wordSeed_none {L : ℕ} (P : Params) (X : State L) (h : Weak.seeds P X = ∅) :
    ∀ i, (Weak.out P X).wordSeed i = none := by
  rintro (i | ⟨m, ⟨⟨⟨i, κ⟩, hv⟩, w⟩, hw⟩)
  · rfl
  · cases κ <;> simp only [Weak.ValidSeed] at hv
    all_goals first
      | rfl
      | (exfalso; rw [h] at hv; exact absurd hv.2 (Finset.notMem_empty _))

end PX
