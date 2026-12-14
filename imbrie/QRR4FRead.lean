import imbrie.QRD8Route
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRSplit
import imbrie.QUO2aRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUCoreRow
import imbrie.QPD8bRad
import imbrie.QXFinal3

/-! # QRR4FRead · R4 (D8) for later readers by gap-free Weyl on the read slices

Log: `QR_R4F_log.md`. New file; nothing upstream edited.

**The point.** A later table `τ''` reads the row's labels `u, v` (which differ only inside the core's block)
as CONTEXT: its entry is the sorted eigenvalue `a` of the slice of its birth matrix at the context of `u`,
resp. `v` (`QUO2aRun.canonTab`). Write the two slices as `M + V` and `M + U`: `M` the slice of the items not
meeting the core's block (the same at both contexts), `V`, `U` those meeting it. Then
`τ''(u,u) − τ''(v,v) = λ_a(M + V) − λ_a(M + U)`. When the run moves (`M → M'`, …),
`|Δ[λ_a(M+V) − λ_a(M+U)]| ≤ 2‖M' − M − c·1‖ + ‖V' − V‖ + ‖U' − U‖` for EVERY real `c`
(`pair_split_le`): no gap, no frame Lipschitz bound, and the scalar part of `ΔM` (items not meeting the
reader's block, which act on its slices as numbers) drops out (the shift `c`). With `QRR4FGeo` this is
the whole content of R4: what is left of `ΔM` is carried by items joining the core's neighbourhood to the
reader's block, which span the separation `> 10^16 m`.

* `pair_shift_le`, **`pair_split_le`**: the matrix level.
* `ReadSlices`, `ReadSlices.val`, **`ReadSlices.val_sub_le`**: a family of readers.
* `TabRestRadR` (route form: the intermediate run `ringFrz` at `dil x` against the own run at `x`, as
  `QPD8b.HighPosRadR`), `RingInertTR` (S5 for the table remainder, NOT proved), **`tabRestRad_of_route`**.
* `ReadRep` (the slice readout of `remR` at the two points with the response bound: the residual),
  **`tabRestRadR_of_slices`**, **`tabRestRad_late_of_canon`**.
* **`coreRowRad_slices`** / **`coreRowRad_F3`**: `QRD8.coreRowRad_route` with `hrem` discharged.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open ImbrieModel QPRun

namespace QRR4F
open QPT1Price QPRLT1 QPDR ImbrieModel.SLPolar QUO2aRun I1OpStep
  I1OpRun QUCore QPD8b QRD8 QXFinal3

/-! ## 1. Matrix level -/

section Mat
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gap-free two-context Weyl with a common shift.** -/
theorem pair_shift_le {Ku Kv Ku' Kv' : Matrix ι ι ℂ} (hu : Ku.IsHermitian) (hv : Kv.IsHermitian)
    (hu' : Ku'.IsHermitian) (hv' : Kv'.IsHermitian) (c : ℝ) (a : ι) :
    |(QUGaugeBorel.eig Ku' a - QUGaugeBorel.eig Kv' a) - (QUGaugeBorel.eig Ku a - QUGaugeBorel.eig Kv a)| ≤
      ‖Ku' - Ku - (c : ℂ) • 1‖ + ‖Kv' - Kv - (c : ℂ) • 1‖ := by
  rw [QUGaugeBorel.eig_of hu, QUGaugeBorel.eig_of hv, QUGaugeBorel.eig_of hu', QUGaugeBorel.eig_of hv']
  have h1 := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le hu' hu c a
  have h2 := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le hv' hv c a
  have e : (hu'.eigenvalues a - hv'.eigenvalues a) - (hu.eigenvalues a - hv.eigenvalues a) =
      (hu'.eigenvalues a - hu.eigenvalues a - c) - (hv'.eigenvalues a - hv.eigenvalues a - c) := by ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **The read of a later table moves by at most `2‖ΔM − c‖ + ‖ΔV‖ + ‖ΔU‖`**, for every scalar `c`. -/
theorem pair_split_le {M V U M' V' U' : Matrix ι ι ℂ} (hu : (M + V).IsHermitian) (hv : (M + U).IsHermitian)
    (hu' : (M' + V').IsHermitian) (hv' : (M' + U').IsHermitian) (c : ℝ) (a : ι) :
    |(QUGaugeBorel.eig (M' + V') a - QUGaugeBorel.eig (M' + U') a) -
        (QUGaugeBorel.eig (M + V) a - QUGaugeBorel.eig (M + U) a)| ≤
      2 * ‖M' - M - (c : ℂ) • 1‖ + ‖V' - V‖ + ‖U' - U‖ := by
  have h := pair_shift_le hu hv hu' hv' c a
  have e1 : M' + V' - (M + V) - (c : ℂ) • 1 = (M' - M - (c : ℂ) • 1) + (V' - V) := by abel
  have e2 : M' + U' - (M + U) - (c : ℂ) • 1 = (M' - M - (c : ℂ) • 1) + (U' - U) := by abel
  rw [e1, e2] at h
  have n1 := norm_add_le (M' - M - (c : ℂ) • 1) (V' - V)
  have n2 := norm_add_le (M' - M - (c : ℂ) • 1) (U' - U)
  linarith

end Mat

/-! ## 2. A family of readers -/

section Fam
variable {ρ : Type*} {ι : ρ → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

/-- **The read slices of the later tables**: per reader `j`, the common part `M j` and the parts `V j`,
`U j` at the contexts of the two labels; `a j` is the label inside the reader's block (the same for `u`, `v`). -/
structure ReadSlices (a : ∀ j, ι j) where
  M : ∀ j, Matrix (ι j) (ι j) ℂ
  V : ∀ j, Matrix (ι j) (ι j) ℂ
  U : ∀ j, Matrix (ι j) (ι j) ℂ
  hV : ∀ j, (M j + V j).IsHermitian
  hU : ∀ j, (M j + U j).IsHermitian

/-- The total read `Σ_j (τ_j(u,u) − τ_j(v,v))`. -/
def ReadSlices.val {a : ∀ j, ι j} (S : ReadSlices a) (J : Finset ρ) : ℝ :=
  ∑ j ∈ J, (QUGaugeBorel.eig (S.M j + S.V j) (a j) - QUGaugeBorel.eig (S.M j + S.U j) (a j))

/-- The response of two read families, with per-reader shifts `c`. -/
def respR {a : ∀ j, ι j} (S₁ S₀ : ReadSlices a) (J : Finset ρ) (c : ρ → ℝ) : ℝ :=
  ∑ j ∈ J, (2 * ‖S₁.M j - S₀.M j - (c j : ℂ) • 1‖ + ‖S₁.V j - S₀.V j‖ + ‖S₁.U j - S₀.U j‖)

/-- **The total read moves by at most the response.** -/
theorem ReadSlices.val_sub_le {a : ∀ j, ι j} (S₁ S₀ : ReadSlices a) (J : Finset ρ) (c : ρ → ℝ) :
    |S₁.val J - S₀.val J| ≤ respR S₁ S₀ J c := by
  unfold ReadSlices.val respR
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact pair_split_le (S₀.hV j) (S₀.hU j) (S₁.hV j) (S₁.hU j) (c j) (a j)

end Fam

/-! ## 3. `TabRestRad` from the route form and the read slices -/

section Route
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

variable (F par' γ L e r) in
/-- **R4, route form**: the table remainder of the intermediate run (`ringFrz`: tested births in-run, ring
births frozen at the frames of the run at `x`) at `dil x` against the own run at `x`. -/
def TabRestRadR (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) (β₂ : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    |QRD8.remR F par' γ L e r (fun _ => ringFrz F par' γ L e r T Rx cn x (dil S u x)) cn τ₀ m₁ (dil S u x) -
      QRD8.remR F par' γ L e r Rx cn τ₀ m₁ x| ≤ (∑ c ∈ S, β₂ c * |x c|) * |u - 1|

variable (F par' γ L e r) in
/-- **The ring half for the table remainder** (S5 on the later tables' read sets; NOT proved): at the same
input, the own run and the intermediate run have the same table remainder. -/
def RingInertTR (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    QRD8.remR F par' γ L e r Rx cn τ₀ m₁ (dil S u x) =
      QRD8.remR F par' γ L e r (fun _ => ringFrz F par' γ L e r T Rx cn x (dil S u x)) cn τ₀ m₁ (dil S u x)

/-- **Bridge**: ring half + route form ⇒ `QRD8.TabRestRad`. -/
theorem tabRestRad_of_route (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) (β₂ : coords e → ℝ)
    (hring : RingInertTR F par' γ L e r T D S Rx cn τ₀ m₁)
    (hroute : TabRestRadR F par' γ L e r T D S Rx cn τ₀ m₁ β₂) :
    QRD8.TabRestRad F par' γ L e r D S Rx cn τ₀ m₁ β₂ := by
  intro x hx u hu hux
  rw [hring x hx u hu hux]
  exact hroute x hx u hu hux

variable (F par' γ L e r) in
/-- **The read readout with its response** (the residual of R4 after Weyl): at every pair `x`, `dil x` of
`D`, the table remainders of the intermediate run at `dil x` and of the own run at `x` are the totals of two
read families over the same readers `J` and inside labels `a`, and for some shifts `c` the response is
radially bounded. (Readout: R1 (i)–(iv) + P8 block facts + (TC) at the readers; response: the read set's
items and the reader-block items moved by the core's dilation, `QRR4FGeo`.) -/
def ReadRep (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) (β₂ : coords e → ℝ) {ρ : Type*} (J : Finset ρ) (ι : ρ → Type)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (a : ∀ j, ι j) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∃ (S₁ S₀ : ReadSlices a) (c : ρ → ℝ),
      QRD8.remR F par' γ L e r (fun _ => ringFrz F par' γ L e r T Rx cn x (dil S u x)) cn τ₀ m₁ (dil S u x) =
          S₁.val J ∧
        QRD8.remR F par' γ L e r Rx cn τ₀ m₁ x = S₀.val J ∧
        respR S₁ S₀ J c ≤ (∑ c ∈ S, β₂ c * |x c|) * |u - 1|

/-- **Route form of R4 from the read readout** (gap-free Weyl). -/
theorem tabRestRadR_of_slices (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) (β₂ : coords e → ℝ) {ρ : Type*} (J : Finset ρ) (ι : ρ → Type)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (a : ∀ j, ι j)
    (hrep : ReadRep F par' γ L e r T D S Rx cn τ₀ m₁ β₂ J ι a) :
    TabRestRadR F par' γ L e r T D S Rx cn τ₀ m₁ β₂ := by
  intro x hx u hu hux
  obtain ⟨S₁, S₀, c, h1, h0, hr⟩ := hrep x hx u hu hux
  rw [h1, h0]
  exact (S₁.val_sub_le S₀ J c).trans hr

/-- **R4 for later readers** (every reader is late: `QRR4D.reader_tag_F3`): the ring half + the read readout
⇒ `QRD8.TabRestRad`. Rows without a reader are the case `J = ∅`, or directly
`QRD8.tabRestRad_zero`. -/
theorem tabRestRad_late_of_canon (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) (β₂ : coords e → ℝ) {ρ : Type*} (J : Finset ρ) (ι : ρ → Type)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (a : ∀ j, ι j)
    (hring : RingInertTR F par' γ L e r T D S Rx cn τ₀ m₁)
    (hrep : ReadRep F par' γ L e r T D S Rx cn τ₀ m₁ β₂ J ι a) :
    QRD8.TabRestRad F par' γ L e r D S Rx cn τ₀ m₁ β₂ :=
  tabRestRad_of_route T D S Rx cn τ₀ m₁ β₂ hring (tabRestRadR_of_slices T D S Rx cn τ₀ m₁ β₂ J ι a hrep)

end Route

/-! ## 4. The core row -/

section Core
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey}

/-- **The core row with R4 discharged by the read readout**: `QRD8.coreRowRad_route` with `hrem` from
`tabRestRad_late_of_canon`. Inputs besides D8's: `RingInertTR` (S5, table remainder) and `ReadRep`. -/
def coreRowRad_slices {D : Set (coords e → ℝ)} (M : QUDRBirth.CoreM4 F γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) (m₁ : (coords e → ℝ) → ℕ) (βF β₁ β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N : Bix → coords e → ℝ} {ρ : Type*} (J : Finset ρ) (ι : ρ → Type)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (a : ∀ j, ι j) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hF : ∀ x ∈ D, Fx x = FeR F par' γ L e r (Rx x) cn x)
    (hlam : ∀ x ∈ D, eigΛ M.K M.ia M.ib x = lamD F par' γ L e r (Rx x) cn x k τ₀)
    (hring : RingInertHP F par' γ L e r T D M.S Rx cn m₁)
    (hfro : FrozenHP F par' γ L e r T D M.S Rx cn m₁ βF)
    (hinv : ItemInvHP F par' γ L e r T D M.S Rx cn W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : EndHP D M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hringT : RingInertTR F par' γ L e r T D M.S Rx cn τ₀ m₁)
    (hrep : ReadRep F par' γ L e r T D M.S Rx cn τ₀ m₁ β₂ J ι a)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤ 1 / 5 * (F.P γ).ε ^ (F.bp.κB * M.m)) :
    QCPair.CoreRowRad F γ e n D Fx :=
  QRD8.coreRowRad_route M Fx T Rx cn τ₀ m₁ βF β₁ β₂ hW hε hF hlam hring hfro hinv hd hend hprod hclos
    (tabRestRad_late_of_canon T D M.S Rx cn τ₀ m₁ β₂ J ι a hringT hrep) β_nonneg budget

/-- **`coreRowRad_F3`**: the same at the family `F3 P q` (the core-row disjunct of `radD`). -/
def coreRowRad_F3 {P : DisorderLaw} {q : Par} {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 (F3 P q) γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) (m₁ : (coords e → ℝ) → ℕ) (βF β₁ β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N : Bix → coords e → ℝ} {ρ : Type*} (J : Finset ρ) (ι : ρ → Type)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (a : ∀ j, ι j) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hF : ∀ x ∈ D, Fx x = FeR (F3 P q) par' γ L e r (Rx x) cn x)
    (hlam : ∀ x ∈ D, eigΛ M.K M.ia M.ib x = lamD (F3 P q) par' γ L e r (Rx x) cn x k τ₀)
    (hring : RingInertHP (F3 P q) par' γ L e r T D M.S Rx cn m₁)
    (hfro : FrozenHP (F3 P q) par' γ L e r T D M.S Rx cn m₁ βF)
    (hinv : ItemInvHP (F3 P q) par' γ L e r T D M.S Rx cn W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : EndHP D M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hringT : RingInertTR (F3 P q) par' γ L e r T D M.S Rx cn τ₀ m₁)
    (hrep : ReadRep (F3 P q) par' γ L e r T D M.S Rx cn τ₀ m₁ β₂ J ι a)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤ 1 / 5 * ((F3 P q).P γ).ε ^ ((F3 P q).bp.κB * M.m)) :
    QCPair.CoreRowRad (F3 P q) γ e n D Fx :=
  coreRowRad_slices M Fx T Rx cn τ₀ m₁ βF β₁ β₂ J ι a hW hε hF hlam hring hfro hinv hd hend hprod hclos
    hringT hrep β_nonneg budget

end Core

end QRR4F
