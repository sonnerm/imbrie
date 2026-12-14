import imbrie.GFSP2Split
import imbrie.GFSP2Pass
import imbrie.QPDRSplit
import imbrie.QPRLT1
import imbrie.QPT1Price

/-! # QUDRBirth · M4: the birth matrix of a pure-core row

Round QA against upstream, prefix `QUDR` (goal 13). Log: `QU_DR_log.md`. Target: the M4 fields of
DRAE's `QPDRAe.CoreRowAe` (equivalently of `QPRLK.CoreRowOn` without `m_pos`, `card`): `S`, `S_ne`,
`m`, `m_le`, `d`, `K`, `K_herm`, `K_hom`, `ia`, `ib`, `N`, `N_nonneg`, `norm`, `test`.

**1. Vacuity (finding).** `CoreM4` collects exactly these fields; `CoreM4.trivial` inhabits it for
every key, grade and domain (`S = {k₀}`, `m = 0`, `K x = diag(0, |x_{k₀}|)`, `N x = |x_{k₀}|`;
`coreM4_nonempty`). So the M4 fields alone are no constraint: a core row is a *choice* of a leading
part `Λ = eigΛ K ia ib` whose remainder `Ft − Λ` then has to satisfy `β`, `budget`, `lip`, `der`
(M1, M2). M4's content is the choice `K := the birth block of the actual run`, which pins `Λ` to
DR §10's `F_B^birth = λ_{z_B}(K_B^η) − λ_{z'_B}(K_B^η)`.

**2. The radial extension** `radExt S N K x = N(x) · K(x / N(x))` (`0` where `N x ≤ 0`): Hermitian
and homogeneous of degree one by construction (`radExt_herm`, `radExt_hom`, for any `N` homogeneous
of degree one); at the normalized point it is `K` (`radExt_normal`). Where the sorted spectrum of `K`
is homogeneous between `x` and `x/N(x)` (`SpecHomN`, W9 of the structure companion for the birth
spectrum; eigenvalues only, no eigenvector), its leading part is the actual one
(`eigΛ_radExt_eq`), and the normalized test follows from the gap at `x` (`test_radExt`).

**3. Labels (S4's DR-LINK bridge).** `reidx` reindexes a block on the inside configurations to
`Fin (card ι)`; **`lam_reidx`**: `SmoothGate.lam (reidx A) a = hA.eigenvalues₀ a` (the sorted spectrum is
invariant under the reindexing; `QP_S4_log.md` Q1(b) asked for this, "written nowhere");
`eigenvalues_eq_lam`: the eigenvalue that `Diag.spectral` puts at the configuration `c`
(`QPGauge.spectral_canon`) is `lam (reidx A)` at the sorted position `(equivOfCardEq _).symm c`;
`gap_reidx`: pairwise gaps of the eigenvalues give pairwise gaps of distinct sorted positions.

**4. The block of a birth of the local run.** `BirthBlock` (an abstract block family with the two run
statements: the gap on `D` and `SpecHomN`) gives `CoreM4` (`BirthBlock.toM4`, `test` proved) whose
leading part is the actual eigenvalue difference at the labels (**`BirthBlock.eigΛ_eq`**). For the run:
`birthSlice` (the slice at a context of `birthOp` at the post-pass state of the local run at the
birth's clock), `birthRad` (`r_{Q_B}` at the local sample); **`gap_of_gapOK`**: the rule's birth test
`GapOK` (`2g_B = r_{Q_B} ε^{κ_B a_{k+1}}`) makes the slice Hermitian with all gaps
`≥ r_{Q_B} ε^{κ_B a_{k+1}}`; `gapOK_of_Dr`: `Dr` contains `GapOK` for every birth of the local history
inside `Q`; **`BirthRun.toBlock`**: the block of the actual run, with `test` proved from `Dr`, under the
named hypotheses `S_ne`, `m_le`, `N_hom`, `norm` (geometry of `Q_B`), `herm` (Hermiticity at the
normalized points; `birthSlice_herm` gives it from Hermiticity of the local start, `hermSt_wRunC`),
`hom` (`SpecHomN`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP

namespace QUDRBirth
open QPT1Price QPRLT1 QPDR ImbrieModel.SLPolar

/-! ## 1. The M4 fields of a core row -/

section M4
variable (F : QPRun.RuleFam) (γ : ℝ) (e : CD.Key) (n : ℕ) (D : Set (coords e → ℝ))

/-- **The M4 fields of a pure-core row** (those of `QPDRAe.CoreRowAe`; `QPRLK.CoreRowOn` has also
`m_pos`, `card`): the block `S`, the tag `m`, the matrix `K` (Hermitian, homogeneous of degree one
in `S`), the label indices, the block norm `N` and the normalized birth-gap test. -/
structure CoreM4 where
  S : Finset (coords e)
  S_ne : S.Nonempty
  m : ℕ
  m_le : F.bp.κB * m ≤ F.bp.κB * n / F.par.qm
  d : ℕ
  K : (coords e → ℝ) → Matrix (Fin d) (Fin d) ℂ
  K_herm : ∀ x, (K x).IsHermitian
  K_hom : ∀ x, ∀ u : ℝ, 0 < u → K (dil S u x) = (u : ℂ) • K x
  ia : Fin d
  ib : Fin d
  N : (coords e → ℝ) → ℝ
  N_nonneg : ∀ x ∈ D, 0 ≤ N x
  norm : ∀ x ∈ D, ∀ k ∈ S, |x k| ≤ N x
  test : ∀ x ∈ D, 0 < N x → (F.P γ).ε ^ (F.bp.κB * m) ≤ |eigΛ K ia ib (dil S (N x)⁻¹ x)|

end M4

variable {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {n : ℕ} {D : Set (coords e → ℝ)}

theorem W_smul (u a : ℝ) : SmoothGate.W (u * a) () = (u : ℂ) • SmoothGate.W a () := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SmoothGate.W, Matrix.diagonal]

/-- **Vacuity of the M4 fields**: `S = {k₀}`, `m = 0`, `K x = diag(0, |x_{k₀}|)`, `N x = |x_{k₀}|`. -/
def CoreM4.trivial (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm) (k₀ : coords e) : CoreM4 F γ e n D where
  S := {k₀}
  S_ne := Finset.singleton_nonempty _
  m := 0
  m_le := by
    simp only [Nat.cast_zero, mul_zero]
    exact div_nonneg (mul_nonneg hκ (Nat.cast_nonneg n)) hq.le
  d := 2
  K := fun x => SmoothGate.W |x k₀| ()
  K_herm := fun x => SmoothGate.W_herm _ ()
  K_hom := fun x u hu => by
    have : dil {k₀} u x k₀ = u * x k₀ := by simp [dil]
    simp only [this, abs_mul, abs_of_pos hu]
    exact W_smul u |x k₀|
  ia := 0
  ib := 1
  N := fun x => |x k₀|
  N_nonneg := fun x _ => abs_nonneg _
  norm := fun x _ k hk => by rw [Finset.mem_singleton.mp hk]
  test := fun x _ hx => by
    have h1 : dil {k₀} (|x k₀|)⁻¹ x k₀ = (|x k₀|)⁻¹ * x k₀ := by simp [dil]
    unfold eigΛ
    rw [SmoothGate.abs_lam_W, h1, abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ hx.ne']
    simp

/-- **The M4 fields alone hold for every key, grade and domain** (`κ_B ≥ 0`, `q_- > 0`). -/
theorem coreM4_nonempty (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm) (k₀ : coords e) :
    Nonempty (CoreM4 F γ e n D) :=
  ⟨CoreM4.trivial hκ hq k₀⟩


section Radial
variable {κ : Type*} [DecidableEq κ] (S : Finset κ) (N : (κ → ℝ) → ℝ) {d : ℕ}
  (K : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)

/-- **The radial extension** of a matrix family from the normalized points `N = 1`. -/
def radExt (x : κ → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  if 0 < N x then ((N x : ℝ) : ℂ) • K (dil S (N x)⁻¹ x) else 0

/-- **Homogeneity of the sorted spectrum between `x` and `x/N(x)`** (W9 for the birth spectrum). -/
def SpecHomN (x : κ → ℝ) : Prop :=
  ∀ a, SmoothGate.lam (K (dil S (N x)⁻¹ x)) a = (N x)⁻¹ * SmoothGate.lam (K x) a

variable {S N K}

theorem radExt_herm (hK : ∀ x, 0 < N x → (K (dil S (N x)⁻¹ x)).IsHermitian) (x : κ → ℝ) :
    (radExt S N K x).IsHermitian := by
  unfold radExt
  split_ifs with h
  · have hK' := hK x h
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hK'.eq]
    simp
  · exact Matrix.isHermitian_zero

theorem radExt_hom (hN : ∀ x, ∀ u : ℝ, 0 < u → N (dil S u x) = u * N x) (x : κ → ℝ) (u : ℝ)
    (hu : 0 < u) : radExt S N K (dil S u x) = (u : ℂ) • radExt S N K x := by
  unfold radExt
  rw [hN x u hu]
  by_cases h : 0 < N x
  · have h' : 0 < u * N x := mul_pos hu h
    simp only [h', h, ↓reduceIte]
    rw [SLRadial.dil_dil, smul_smul]
    have e1 : (u * N x)⁻¹ * u = (N x)⁻¹ := by field_simp
    rw [e1]
    push_cast
    ring_nf
  · have h' : ¬ 0 < u * N x := by
      intro hc
      exact h (pos_of_mul_pos_right hc hu.le)
    simp only [h', h, ↓reduceIte, smul_zero]

theorem radExt_normal (hN : ∀ x, ∀ u : ℝ, 0 < u → N (dil S u x) = u * N x) {x : κ → ℝ}
    (hx : 0 < N x) : radExt S N K (dil S (N x)⁻¹ x) = K (dil S (N x)⁻¹ x) := by
  unfold radExt
  have h1 : N (dil S (N x)⁻¹ x) = 1 := by
    rw [hN x _ (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']
  have hd1 : dil S 1 (dil S (N x)⁻¹ x) = dil S (N x)⁻¹ x := by
    funext k; by_cases hk : k ∈ S <;> simp [dil, hk]
  simp only [h1, one_pos, ↓reduceIte, inv_one, hd1, Complex.ofReal_one, one_smul]

theorem eigΛ_radExt (hK : ∀ x, 0 < N x → (K (dil S (N x)⁻¹ x)).IsHermitian) {x : κ → ℝ} (hx : 0 < N x)
    (a b : Fin d) :
    eigΛ (radExt S N K) a b x = N x * eigΛ K a b (dil S (N x)⁻¹ x) := by
  unfold eigΛ
  have e : radExt S N K x = ((N x : ℝ) : ℂ) • K (dil S (N x)⁻¹ x) := by
    unfold radExt; simp only [hx, ↓reduceIte]
  rw [e, SmoothGate.lam_smul (hK x hx) hx, SmoothGate.lam_smul (hK x hx) hx]
  ring

theorem eigΛ_normal {x : κ → ℝ} (hW : SpecHomN S N K x) (a b : Fin d) :
    eigΛ K a b (dil S (N x)⁻¹ x) = (N x)⁻¹ * eigΛ K a b x := by
  unfold eigΛ
  rw [hW a, hW b]
  ring

theorem eigΛ_radExt_eq (hK : ∀ x, 0 < N x → (K (dil S (N x)⁻¹ x)).IsHermitian) {x : κ → ℝ} (hx : 0 < N x)
    (hW : SpecHomN S N K x) (a b : Fin d) :
    eigΛ (radExt S N K) a b x = eigΛ K a b x := by
  rw [eigΛ_radExt hK hx, eigΛ_normal hW, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

theorem test_radExt (hN : ∀ x, ∀ u : ℝ, 0 < u → N (dil S u x) = u * N x) {x : κ → ℝ}
    (hx : 0 < N x) (hW : SpecHomN S N K x) {g : ℝ} {a b : Fin d}
    (hgap : N x * g ≤ |eigΛ K a b x|) :
    g ≤ |eigΛ (radExt S N K) a b (dil S (N x)⁻¹ x)| := by
  have h1 : eigΛ (radExt S N K) a b (dil S (N x)⁻¹ x) = eigΛ K a b (dil S (N x)⁻¹ x) := by
    unfold eigΛ; rw [radExt_normal hN hx]
  rw [h1, eigΛ_normal hW, abs_mul, abs_inv, abs_of_pos hx]
  rw [le_inv_mul_iff₀ hx]
  exact hgap

end Radial

section Reindex
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A block reindexed to `Fin (card ι)` along `Fintype.equivFin`. -/
def reidx (A : Matrix ι ι ℂ) : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
  Matrix.reindex (Fintype.equivFin ι) (Fintype.equivFin ι) A

omit [DecidableEq ι] in
theorem reidx_herm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (reidx A).IsHermitian :=
  hA.submatrix _

open Polynomial in
/-- **The sorted spectrum is invariant under the reindexing** (S4 DR-LINK). -/
theorem lam_reidx {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : Fin (Fintype.card ι)) :
    SmoothGate.lam (reidx A) a = hA.eigenvalues₀ a := by
  have hR := reidx_herm hA
  simp only [SmoothGate.lam, hR, dite_true]
  let f : Fin (Fintype.card ι) → ℝ := fun i =>
    hR.eigenvalues₀ (Fin.cast (Fintype.card_fin (Fintype.card ι)).symm i)
  have hc : (reidx A).charpoly = A.charpoly := Matrix.charpoly_reindex _ _
  have h1 := hR.roots_charpoly_eq_eigenvalues₀
  have h2 := hA.roots_charpoly_eq_eigenvalues₀
  rw [hc, h2] at h1
  have hl : List.ofFn hR.eigenvalues₀ = List.ofFn f :=
    List.ofFn_congr (Fintype.card_fin (Fintype.card ι)) _
  have hm : ((List.ofFn f : List ℝ) : Multiset ℝ) = ((List.ofFn hA.eigenvalues₀ : List ℝ) : Multiset ℝ) := by
    apply Multiset.map_injective Complex.ofReal_injective
    rw [← hl]
    rw [← Fin.univ_val_map, ← Fin.univ_val_map]
    rw [Multiset.map_map, Multiset.map_map]
    exact h1.symm
  have hp : (List.ofFn f).Perm (List.ofFn hA.eigenvalues₀) := Multiset.coe_eq_coe.mp hm
  have af : Antitone f := fun i j hij => hR.eigenvalues₀_antitone (by simpa using hij)
  have s1 : (List.ofFn f).Pairwise (· ≥ ·) := List.sortedGE_iff_pairwise.mp af.sortedGE_ofFn
  have s2 : (List.ofFn hA.eigenvalues₀).Pairwise (· ≥ ·) :=
    List.sortedGE_iff_pairwise.mp hA.eigenvalues₀_antitone.sortedGE_ofFn
  have := List.ofFn_injective (List.Perm.eq_of_pairwise' s1 s2 hp)
  show f a = _
  exact congrFun this a

theorem eigenvalues_eq_lam {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ι) :
    hA.eigenvalues c =
      SmoothGate.lam (reidx A) ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm c) := by
  rw [lam_reidx hA]; rfl

theorem gap_reidx {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {s : ℝ}
    (hgap : ∀ c c' : ι, c ≠ c' → s ≤ |hA.eigenvalues c - hA.eigenvalues c'|)
    (a b : Fin (Fintype.card ι)) (hab : a ≠ b) :
    s ≤ |SmoothGate.lam (reidx A) a - SmoothGate.lam (reidx A) b| := by
  set E := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) : Fin _ ≃ ι)
  have ha := eigenvalues_eq_lam hA (E a)
  have hb := eigenvalues_eq_lam hA (E b)
  simp only [Equiv.symm_apply_apply, E] at ha hb
  rw [← ha, ← hb]
  exact hgap _ _ (fun h => hab (E.injective h))

end Reindex


/-! ## The birth block of a pure-core row -/

section Block
variable (F γ e n D)
variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- **A birth block for a pure-core row on the domain `D`**: Hermitian blocks `A x` on the inside
configurations `ι` of the birth box, the two labels `za ≠ zb` on `B` (same context), the
coordinates `S` of `Q_B`, the tag `m`, the radius `N`, the gap on `D` and `SpecHomN` on `D`. -/
structure BirthBlock where
  A : (coords e → ℝ) → Matrix ι ι ℂ
  za : ι
  zb : ι
  z_ne : za ≠ zb
  S : Finset (coords e)
  S_ne : S.Nonempty
  m : ℕ
  m_le : F.bp.κB * m ≤ F.bp.κB * n / F.par.qm
  N : (coords e → ℝ) → ℝ
  N_hom : ∀ x, ∀ u : ℝ, 0 < u → N (dil S u x) = u * N x
  N_nonneg : ∀ x ∈ D, 0 ≤ N x
  norm : ∀ x ∈ D, ∀ k ∈ S, |x k| ≤ N x
  herm : ∀ x, 0 < N x → (A (dil S (N x)⁻¹ x)).IsHermitian
  gap : ∀ x ∈ D, ∀ a b : Fin (Fintype.card ι), a ≠ b →
    N x * (F.P γ).ε ^ (F.bp.κB * m) ≤
      |SmoothGate.lam (reidx (A x)) a - SmoothGate.lam (reidx (A x)) b|
  hom : ∀ x ∈ D, 0 < N x → SpecHomN S N (fun y => reidx (A y)) x

variable {F γ e n D ι}

/-- **M4 from a birth block**: `K := radExt S N (reidx ∘ A)`, `ia, ib` the sorted positions of the
labels; `test` from the gap and `SpecHomN`. -/
def BirthBlock.toM4 (B : BirthBlock F γ e n D ι) : CoreM4 F γ e n D where
  S := B.S
  S_ne := B.S_ne
  m := B.m
  m_le := B.m_le
  d := Fintype.card ι
  K := radExt B.S B.N (fun y => reidx (B.A y))
  K_herm := radExt_herm fun x hx => reidx_herm (B.herm x hx)
  K_hom := radExt_hom B.N_hom
  ia := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm B.za
  ib := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm B.zb
  N := B.N
  N_nonneg := B.N_nonneg
  norm := B.norm
  test := fun x hx hN => test_radExt B.N_hom hN (B.hom x hx hN)
    (B.gap x hx _ _ fun h => B.z_ne ((Fintype.equivOfCardEq _).symm.injective h))

/-- **The leading part is the actual one**: on `D` (where `N > 0`), `eigΛ K ia ib x` is the difference
of the eigenvalues that `Diag.spectral` puts at the two labels (DR §10, `F_B^birth`). -/
theorem BirthBlock.eigΛ_eq (B : BirthBlock F γ e n D ι) {x : coords e → ℝ} (hx : x ∈ D)
    (hN : 0 < B.N x) (hA : (B.A x).IsHermitian) :
    eigΛ B.toM4.K B.toM4.ia B.toM4.ib x = hA.eigenvalues B.za - hA.eigenvalues B.zb := by
  have h1 := eigΛ_radExt_eq (S := B.S) (N := B.N) (K := fun y => reidx (B.A y))
    (fun x hx => reidx_herm (B.herm x hx)) hN (B.hom x hx hN)
    ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm B.za)
    ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm B.zb)
  refine h1.trans ?_
  unfold eigΛ
  rw [eigenvalues_eq_lam hA B.za, eigenvalues_eq_lam hA B.zb]

end Block

/-! ## The birth block of the local run -/

section Run
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
  (k : ℕ) (q : PP.Iv × PP.Iv × PP.Iv)

/-- The state of the local run after the completed pass of clock `k`. -/
abbrev zL (x : coords e → ℝ) : GState L :=
  FC.wPassC par' (QPT1Def.WT F par' γ (ofBox e x)) (runL F par' γ L e r x k)

/-- **The birth block of the local run**: the slice at the context `y` of the birth matrix `K_B`
(`RS.birthOp`) of the birth `q = (C, B, S)` at the post-pass state of clock `k`. -/
def birthSlice (y : I1FEmb.Cfg (RS.clip L q.2.2 \ RS.clip L q.2.1)) (x : coords e → ℝ) :
    BHFibers.Block (RS.clip L q.2.1) :=
  BHFibers.slice (RS.clip L q.2.1)
    (birthOp (F.Pr γ (ofBox e x)) (zL F par' γ L e r k x) q.1 q.2.1)
    (I1WRun.ctxOut (RS.clip L q.2.1) (RS.clip L q.2.2) y)

/-- `r_{Q_B}` at the local sample (the box of the birth's guard at its clock). -/
def birthRad (x : coords e → ℝ) : ℝ :=
  rad (ofBox e x) (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (zL F par' γ L e r k x).st.k q.2.2)

theorem zL_k (x : coords e → ℝ) : (zL F par' γ L e r k x).st.k = k + 1 :=
  QPRLBox.clock_runT F par' γ L (ofBox e x) (maskL e r) (decH r.1) k

variable {F par' γ L e r k q}

/-- **The rule's birth test gives the normalized gap**: `GapOK` (with `B ∩ Λ ≠ ∅`) makes every slice
Hermitian with all pairwise gaps `≥ r_{Q_B} ε^{κ_B a_{k+1}}`. -/
theorem gap_of_gapOK {x : coords e → ℝ} (y : I1FEmb.Cfg (RS.clip L q.2.2 \ RS.clip L q.2.1))
    (hB : (RS.clip L q.2.1).Nonempty)
    (h : I1WAgree.GapOK (QPT1Def.WT F par' γ (ofBox e x)) (ofBox e x) 0 (zL F par' γ L e r k x) q) :
    ∃ hA : (birthSlice F par' γ L e r k q y x).IsHermitian, ∀ c c', c ≠ c' →
      birthRad F par' γ L e r k q x * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (k + 1) : ℝ)) ≤
        |hA.eigenvalues c - hA.eigenvalues c'| := by
  obtain ⟨hg, hgap⟩ := h
  obtain ⟨i₀, hi₀⟩ := hB
  set f₀ : BHFibers.Inside (RS.clip L q.2.1) := fun _ => 0
  set f₁ : BHFibers.Inside (RS.clip L q.2.1) := Function.update f₀ ⟨i₀, hi₀⟩ 1
  have hne : f₁ ≠ f₀ := by
    intro h
    have := congrFun h ⟨i₀, hi₀⟩
    simp [f₁, f₀] at this
  have e2 : 2 * I1WRun.gB (QPT1Def.WT F par' γ (ofBox e x)) (ofBox e x) 0 L
      (zL F par' γ L e r k x).st.k q.2.2 =
      birthRad F par' γ L e r k q x * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (k + 1) : ℝ)) := by
    have hk := zL_k F par' γ L e r k x
    unfold I1WRun.gB birthRad
    rw [hk]
    show 2 * (rad (ofBox e x) (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (k + 1) q.2.2) *
        (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (k + 1) : ℝ)) / 2) =
      rad (ofBox e x) (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (k + 1) q.2.2) *
        (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (k + 1) : ℝ))
    ring
  have hlam : ∀ a, I1WRun.lam
      (birthOp (QPT1Def.WT F par' γ (ofBox e x)).P (zL F par' γ L e r k x) q.1 q.2.1)
      (RS.clip L q.2.1) (RS.clip L q.2.2) y a =
      (if h : (birthSlice F par' γ L e r k q y x).IsHermitian then h.eigenvalues else fun _ => 0) a :=
    fun _ => rfl
  by_cases hH : (birthSlice F par' γ L e r k q y x).IsHermitian
  · refine ⟨hH, fun c c' hcc => ?_⟩
    have := hgap y c c' hcc
    rw [hlam, hlam, e2] at this
    simpa only [hH, ↓reduceDIte] using this
  · exfalso
    have := hgap y f₁ f₀ hne
    rw [hlam, hlam] at this
    simp only [hH, ↓reduceDIte, sub_self, abs_zero] at this
    linarith

/-- `Dr` contains the birth test of every birth of the local history inside `Q`. -/
theorem gapOK_of_Dr {x : coords e → ℝ} (hx : x ∈ Dr F par' γ L e r)
    (hq : q ∈ I1OpRun.birthsAt (decH r.1) k)
    (hbox : (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (zL F par' γ L e r k x).st.k q.2.2).sites ⊆
      QPT1Def.resBox e) :
    I1WAgree.GapOK (QPT1Def.WT F par' γ (ofBox e x)) (ofBox e x) 0 (zL F par' γ L e r k x) q :=
  hx.2.2 k q hq hbox

variable (F par' γ L e)

/-- **A birth of the local run serving a pure-core row**: the domain lies in `Dr`, `q` is a birth of
the local history at clock `k`, meets `Λ`, and its box lies in `Q`. -/
structure BirthRun (n : ℕ) (r : RowKey) (D : Set (coords e → ℝ)) (k : ℕ)
    (q : PP.Iv × PP.Iv × PP.Iv) (y : I1FEmb.Cfg (RS.clip L q.2.2 \ RS.clip L q.2.1)) : Prop where
  sub : D ⊆ Dr F par' γ L e r
  mem : q ∈ I1OpRun.birthsAt (decH r.1) k
  hB : (RS.clip L q.2.1).Nonempty
  box : ∀ x ∈ D,
    (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (zL F par' γ L e r k x).st.k q.2.2).sites ⊆
      QPT1Def.resBox e

end Run

section RunBlock
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
  {r : RowKey} {D : Set (coords e → ℝ)} {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
  {y : I1FEmb.Cfg (RS.clip L q.2.2 \ RS.clip L q.2.1)}

theorem BirthRun.gap (R : BirthRun F par' γ L e n r D k q y) {x : coords e → ℝ} (hx : x ∈ D)
    (a b : Fin (Fintype.card (BHFibers.Inside (RS.clip L q.2.1)))) (hab : a ≠ b) :
    birthRad F par' γ L e r k q x * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (k + 1) : ℝ)) ≤
      |SmoothGate.lam (reidx (birthSlice F par' γ L e r k q y x)) a -
        SmoothGate.lam (reidx (birthSlice F par' γ L e r k q y x)) b| := by
  obtain ⟨hA, hg⟩ := gap_of_gapOK y R.hB (gapOK_of_Dr (R.sub hx) R.mem (R.box x hx))
  exact gap_reidx hA hg a b hab

/-- **The birth block of the actual run**, with the gap on `D` proved from `Dr`. -/
def BirthRun.toBlock (R : BirthRun F par' γ L e n r D k q y) (za zb : BHFibers.Inside (RS.clip L q.2.1))
    (z_ne : za ≠ zb) (S : Finset (coords e)) (S_ne : S.Nonempty)
    (m_le : F.bp.κB * (((F.P γ).a (k + 1) : ℕ) : ℝ) ≤ F.bp.κB * n / F.par.qm)
    (N_hom : ∀ x, ∀ u : ℝ, 0 < u →
      birthRad F par' γ L e r k q (dil S u x) = u * birthRad F par' γ L e r k q x)
    (norm : ∀ x ∈ D, ∀ c ∈ S, |x c| ≤ birthRad F par' γ L e r k q x)
    (herm : ∀ x, 0 < birthRad F par' γ L e r k q x →
      (birthSlice F par' γ L e r k q y (dil S (birthRad F par' γ L e r k q x)⁻¹ x)).IsHermitian)
    (hom : ∀ x ∈ D, 0 < birthRad F par' γ L e r k q x →
      SpecHomN S (birthRad F par' γ L e r k q) (fun z => reidx (birthSlice F par' γ L e r k q y z)) x) :
    BirthBlock F γ e n D (BHFibers.Inside (RS.clip L q.2.1)) where
  A := birthSlice F par' γ L e r k q y
  za := za
  zb := zb
  z_ne := z_ne
  S := S
  S_ne := S_ne
  m := (F.P γ).a (k + 1)
  m_le := m_le
  N := birthRad F par' γ L e r k q
  N_hom := N_hom
  N_nonneg := fun _ _ => Real.sqrt_nonneg _
  norm := norm
  herm := herm
  gap := fun _ hx a b hab => R.gap hx a b hab
  hom := hom

end RunBlock


/-! ## Hermiticity along the local run -/

section Herm
open PX.FC PX.GF.SP2
variable {L : ℕ}

/-- **Hermiticity along `wRunC`** from a Hermitian start, every history (no admissibility). -/
theorem hermSt_wRunC {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} (h0 : I1WHerm.HermSt Y0.st) :
    ∀ j, I1WHerm.HermSt (wRunC par W D ω o Y0 F0 H j).Y.st ∧
      I1WHerm.HermSt (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st := by
  intro j
  induction j with
  | zero =>
    have h : I1WHerm.HermSt (wRunC par W D ω o Y0 F0 H 0).Y.st := h0
    exact ⟨h, herm_cpassC W.P _ _ _ h (fun i => splitT_herm_ord par _ h i)⟩
  | succ j ih =>
    have h1 : I1WHerm.HermSt (wRunC par W D ω o Y0 F0 H (j + 1)).Y.st := I1WHerm.herm_out _ ih.2
    exact ⟨h1, herm_cpassC W.P _ _ _ h1 (fun i => splitT_herm_ord par _ h1 i)⟩

theorem birthOp_slice_herm {P : PX.Params} {Z : GState L} (hZ : I1WHerm.HermSt Z.st) (C B : PP.Iv)
    (S : PP.Iv)
    (y' : I1FEmb.Cfg (RS.clip L S \ RS.clip L B)) :
    (BHFibers.slice (RS.clip L B) (birthOp P Z C B)
      (I1WRun.ctxOut (RS.clip L B) (RS.clip L S) y')).IsHermitian :=
  (I1VFrame.birthOp_herm P Z hZ C B).submatrix _

/-- The birth slice is Hermitian once the local start is (`hermSt_wRunC`, `I1VFrame.birthOp_herm`). -/
theorem birthSlice_herm {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}
    {r : RowKey} {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv} {x : coords e → ℝ}
    (y : I1FEmb.Cfg (RS.clip L q.2.2 \ RS.clip L q.2.1))
    (h0 : I1WHerm.HermSt
      (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)).st) :
    (birthSlice F par' γ L e r k q y x).IsHermitian :=
  birthOp_slice_herm (hermSt_wRunC h0 k).2 q.1 q.2.1 q.2.2 y

end Herm

end QUDRBirth
