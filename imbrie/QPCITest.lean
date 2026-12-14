import imbrie.QPRaise
import imbrie.QPCIComp
import imbrie.QPRestrict

/-! # QPCITest (package CI2, half CI2a): the interface at a failing candidate

Round QA (2026-12-07), package **CI2** of `QP_workorder.md`. Log: `QP_CI2_log.md` (§0 freezes this
file's structures as the interface between CI2a and CI2b). Paper: `CP2_Interaction_Comparison.md`
§§2–3 (CP2-Interaction, CP2-TestState), §6 (witnesses, floor, isolation, tail), §7 (classification).

Notation at a test of stage `j + 1` (`QPRaise`): `Z = passZ F γ ω L j` (end of the weak pass of PX
clock `j + 1`), `U = Z.st.U` (the weak frame: prefix and regular clocks), `H_Λ = boxHam (P γ).γ ω 0 L`.

* `physH F γ ω L j = U H_Λ U*` — the conjugated Hamiltonian in physical coordinates (CP2 (10), left).
* `TestCtx` — the anatomy context of a raise of stage `j + 1` (as in `QPRaise.GapOwner.gap`) with the
  mask clause passed.
* `CIPar` — the constants of the comparison (`μ = μ_cmp`, `ν`, `S`, `C_rem`, `Γ̄`, `K_strip`, `B`, `q₋`).
* `SceneData X I K β η` — **the frozen interface** (CP2 (10), (11), §7 classification, (26), §6.3,
  (22)): `E_J[X] = M₁ ⊗ 1 + c' + R_loc`, `M₁` Hermitian, `‖R_loc‖ ≤ η`, and for every Hermitian window
  operator `b` on the strips, `M₁ − b` lifts the failed block `K`.
* `Inter F γ c` — **CP2-Interaction** (7) in the repository convention, with the frame
  decomposition of `U` (prefix included): `U = ∏_{i<m} e^{A_i}`, `Gens A a m μ`, `Σ a_i ≤ S`.
* `Scene F γ c` — `SceneData` at every failing test, `η = C_rem |J| Γ̄^b` (CP2 (22)).
* `Herm F γ` — CP2 (11), Hermitian part: the birth matrix of a test whose mask passed is Hermitian. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Matrix MBL MFI
open scoped Matrix.Norms.L2Operator
open ImbrieModel PX.PW PX.RS QPRaise

namespace QPCI

open ImbrieModel.LLAStep
open ImbrieModel.FrozenSector (Interval)
open BoundedMBL (Interaction frameProduct)

/-- The conjugated Hamiltonian at the test of stage `j + 1`, in physical coordinates:
`U H_Λ U*`, `U` the weak frame of the state after the weak pass of PX clock `j + 1`. -/
def physH (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) : Op L :=
  ((passZ F γ ω L j).st.U : Op L) * boxHam (F.P γ).γ ω 0 L * star ((passZ F γ ω L j).st.U : Op L)

/-- The birth matrix of the test (`RS.birthOp`), in the state's coordinates. -/
abbrev birthM (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (C B : PP.Iv) : Op L :=
  birthOp (F.Pr γ ω) (passZ F γ ω L j) C B

/-- **The anatomy context of a failing candidate** (`QPRaise.GapOwner.gap` without the gap
failure): a raise `C` of stage `j + 1` with its intermediate register `R1`, candidate `B`, and
the mask clause passed. -/
def TestCtx (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (C B : PP.Iv) (R1 : PP.Reg) : Prop :=
  PP.Event.raise C ∈ F.logAt γ ω L (j + 1) ∧
  rsB_Inv ((F.runAt γ ω L j).2.g1 (cfgS F j) (orc F γ ω L j).seeds) R1 ∧
  R1.round (cfgS F j) (orc F γ ω L j) = .next (R1.raise C (cfgS F j).b) (.raise C) ∧
  PP.CandsPass (cfgS F j) R1 ∧
  (∃ U ∈ R1.eligible (cfgS F j), U.iv = C) ∧
  R1.cand (cfgS F j) C = .ok B ∧
  hard F γ ω L j B = true

/-- **The constants of the comparison** (CP2-I standing parameters, §§2, 6.4, 7, 9, in the
repository convention). `μ`: the comparison rate `μ_cmp` of the generator weights
`e^{μ|X|}‖A_X‖`; `ν ≤ μ − 2S`: the decay rate of CI1's boundary error; `S`: the interaction budget;
`Crem`, `Gbar`: `C_rem` (21) and `Γ̄ = C_norm Γ`; `Ks`: `K_strip` (strip width `β = K_strip a`);
`B`, `qm`: the coupling exponent (`ε^B = |γ|`) and `q₋`. -/
structure CIPar where
  μ : ℝ
  ν : ℝ
  S : ℝ
  Crem : ℝ
  Gbar : ℝ
  Ks : ℕ
  B : ℝ
  qm : ℝ

/-- **The frozen CI2a → CI2b interface** at one failing test: the scene of CP2-I §7 on the window
`I` (`J = S_B^{(K_cmp a)} ∩ Λ`), for the failed block `K` (a slice of the birth matrix), strip
width `β`, tail bound `η`. -/
structure SceneData {L n : ℕ} (X : Op L) (I : Interval L n) {κ : Type} [Fintype κ]
    (K : Matrix κ κ ℂ) (β : ℕ) (η : ℝ) where
  /-- the retained window operator `M₁` (reference summands with witness in `J`, the
  cross-witness terms, `K_B^{ph}`; CP2 §7 "Collect the reference terms …") -/
  M₁ : Op n
  /-- the real scalars (partial traces of the terms whose witness misses `J`) -/
  c' : ℝ
  /-- `E_J[Rem_J]`: the unassigned non-reference records whose witness meets `J` -/
  Rl : Op L
  /-- **CP2 (10) + the classification of §7**: `E_J[U H_Λ U*] = M₁ ⊗ 1 + c' + E_J[Rem_J]`. -/
  decomp : localize (sites I) X = embed I M₁ + (c' : ℂ) • (1 : Op L) + Rl
  /-- `M₁` is Hermitian (CP2 (10): every reference summand Hermitian; (11)). -/
  herm : M₁.IsHermitian
  /-- **CP2 (22) with §6.3** (floor and isolation: every nonzero unassigned record meeting `J` has
  grade `≥ b`; immutable witnesses (18)): `‖E_J[Rem_J]‖ ≤ η`. -/
  tail : ‖Rl‖ ≤ η
  /-- **CP2 (11) + (26)**: on `V_η = H_{B∩Λ} ⊗ |η⟩ ⊗ H_{J∖S}`, `M₁ − b = K ⊗ 1 + 1 ⊗ H_rest` for every
  Hermitian `b` on the strips (they act on `J ∖ S` by (24)); an eigenvector of `H_rest` gives a lift. -/
  block : ∀ b : Op n, b.IsHermitian → SupportedOn (strip I β) (embed I b) → Nonempty (QPCI.Lift K (M₁ - b))

/-- **CP2-Interaction (7), repository convention, with the frame decomposition** (MR O2; CP2-I §§1–2;
CI1 log §1): at every test, the weak frame `U` (prefix inverses and regular clocks) is an ordered
product `∏_{i<m} e^{A_i}` of termwise skew interval interactions with `Bounded μ (a i)` and
`Σ a_i ≤ S`. -/
structure Inter (F : QPRun.RuleFam) (γ : ℝ) (c : CIPar) : Prop where
  frame : ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ j : ℕ,
    ∃ (m : ℕ) (κ : ℕ → Type) (_ : ∀ i, Fintype (κ i)) (A : (i : ℕ) → Interaction L (κ i))
      (a : ℕ → ℝ) (U : ℕ → unitaryGroup (Config L) ℂ),
      QPRestrict.Gens A a m c.μ ∧ (∀ i x, star ((A i).term x) = -(A i).term x) ∧
      (∀ i < m, (U i : Op L) = NormedSpace.exp (A i).total) ∧
      (passZ F γ ω L j).st.U = frameProduct U m ∧ ∑ i ∈ Finset.range m, a i ≤ c.S

/-- **CP2 (11), Hermitian part** (CP2-TestState): at a test whose mask passed, the birth matrix is
Hermitian. Derived from `HermPhys` (`herm_of_phys`). -/
structure Herm (F : QPRun.RuleFam) (γ : ℝ) : Prop where
  herm : ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ (j : ℕ) (C B : PP.Iv) (R1 : PP.Reg),
    TestCtx F γ ω L j C B R1 → (birthM F γ ω L j C B).IsHermitian

/-- **W12 at the test state** (CP2 (10): "every reference summand is Hermitian"; the pending
records too): the physical values `S* F S` of the atoms and pending records of `passZ` are Hermitian.
This is `I1FModel.w12_of_covers` for a state covered by a run of the I1 interface; here it is asked
of the actual run's test state. -/
structure HermPhys (F : QPRun.RuleFam) (γ : ℝ) : Prop where
  atom : ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ (j : ℕ) (C B : PP.Iv) (R1 : PP.Reg),
    TestCtx F γ ω L j C B R1 → ∀ a,
      (star ((passZ F γ ω L j).st.S : Op L) * ((passZ F γ ω L j).st.atom a).op *
        ((passZ F γ ω L j).st.S : Op L)).IsHermitian
  pend : ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ (j : ℕ) (C B : PP.Iv) (R1 : PP.Reg),
    TestCtx F γ ω L j C B R1 → ∀ q,
      (star ((passZ F γ ω L j).st.S : Op L) * ((passZ F γ ω L j).st.pend.entry q).op *
        ((passZ F γ ω L j).st.S : Op L)).IsHermitian

/-- A unitary conjugate of `X` is Hermitian only if `X` is. -/
theorem herm_of_conj {L : ℕ} (S : unitaryGroup (Config L) ℂ) {X : Op L}
    (h : (star (S : Op L) * X * (S : Op L)).IsHermitian) : X.IsHermitian := by
  have hS1 : (S : Op L) * star (S : Op L) = 1 := Unitary.coe_mul_star_self S
  have e : X = (S : Op L) * (star (S : Op L) * X * (S : Op L)) * star (S : Op L) := by
    simp only [← mul_assoc, hS1, one_mul]
    rw [mul_assoc, hS1, mul_one]
  change star X = X
  have h' : star (star (S : Op L) * X * (S : Op L)) = star (S : Op L) * X * (S : Op L) := h.eq
  rw [e, star_mul, star_mul, star_star, h']
  simp only [mul_assoc]

/-- **The birth matrix is Hermitian** when every atom and pending record is (CP2 (11)). -/
theorem birthOp_herm {L : ℕ} (P : PX.Params) (Z : GState L) (C B : PP.Iv)
    (hA : ∀ a, (Z.st.atom a).op.IsHermitian) (hP : ∀ q, (Z.st.pend.entry q).op.IsHermitian) :
    (birthOp P Z C B).IsHermitian := by
  unfold birthOp
  refine IsHermitian.add ?_ ?_
  · change star _ = _
    rw [star_sum]
    exact Finset.sum_congr rfl fun a _ => (hA a).eq
  · change star _ = _
    rw [tsum_star]
    congr 1
    funext q
    split_ifs
    · exact (hP q).eq
    · exact star_zero _

/-- `Herm` from `HermPhys`. -/
theorem herm_of_phys {F : QPRun.RuleFam} {γ : ℝ} (h : HermPhys F γ) : Herm F γ :=
  ⟨fun L ω hu hh j C B R1 ctx => birthOp_herm _ _ C B
    (fun a => herm_of_conj _ (h.atom L ω hu hh j C B R1 ctx a))
    (fun q => herm_of_conj _ (h.pend L ω hu hh j C B R1 ctx q))⟩

/-- **The scene at every failing test** (`SceneData` with `X = U H_Λ U*`, `β = K_strip a`,
`η = C_rem |J| Γ̄^b`, `a = a(j+1)`, `b = a(j+2)`), for every context `e` of the birth matrix. -/
structure Scene (F : QPRun.RuleFam) (γ : ℝ) (c : CIPar) : Prop where
  scene : ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ (j : ℕ) (C B : PP.Iv) (R1 : PP.Reg),
    TestCtx F γ ω L j C B R1 →
    ∀ (n : ℕ) (I : Interval L n), (I.start : ℤ) = (JB F γ ω L j B).lo →
      (n : ℤ) = (JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1 →
      ∀ e : BHFibers.Outside (clip L B),
        Nonempty (SceneData (physH F γ ω L j) I
          (BHFibers.slice (clip L B) (birthM F γ ω L j C B) e)
          (c.Ks * (F.P γ).a (j + 1)) (c.Crem * n * c.Gbar ^ (F.P γ).a (j + 2)))

end QPCI
