import imbrie.QRM11
import imbrie.QPDFull
import imbrie.QPRun
import imbrie.QPFRowII
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef

/-! # QRM11W · M11 W1 (`SliceHomR`): the left boundary bond, the edge spectator, `Dfull` scale invariance

Round of 2026-12-09, prefix `QRM11W`. Log: `QR_M11W_log.md`. Work order: `QRM11W_workorder.md`. New file;
no existing file edited.

**Verdict (log §1).** Interior left bond `(bbox.lo − 1, 2)`: not read by `K_B` (paper, margin two sites:
`CP_W10_Locality.md` §4.2, Lemma R). At the LEFT END OF THE VOLUME (keys with `lo e = −1`, `0 ∈ bbox b`) the
birth matrix reads `J_{−1}` = the coordinate `(−1, 2)` of `crd (QuC e)` (the bare start atom `J_{−1} Z_0`, and
every radius `r_Q` of a box with `Q.lo = 0`), and that coordinate is a SPECTATOR of every admissible plan
(`pivot_edge_none`, proved here). So `SliceHomR` (and `SliceEqvR`) is false as typed there [paper; the
configuration is in the log]. Repair: put `(−1, 2)` into the own block of a core witness with `0 ∈ bbox b`.

**Repair R1 is applied** (main session, after this file was written): `CoreOwn`, `CoreOwnAtP` and
`InBlk (.core b)` now own `(−1, 2)` when `0 ∈ bbox b`. The edge statements below are restated for the repaired
block: `own_cases` carries the R1 disjunct, `pivot_edge_none` excludes `(−1, 2)`, and `edge_pivot_core` (which
replaces the pre-R1 `dilB_edge`, false after R1) says `(−1, 2)` is owned only by a core block whose box contains
site `0`. The pre-R1 obstruction is recorded in the log.

**Proved here.**
* `pivot_edge_none` : in an admissible plan, a coordinate at a site `< 0` with channel `≠ 0`, other than the
  left boundary bond `(−1, 2)`, is a spectator.
* `eig_smul`, `facF_smul`, `projF_smul`, `Wm_smul`, `UFm_smul`, `Dfull_U_smul` : the diagonaliser `Dfull` is
  invariant under `A ↦ u • A`, `u > 0`, on every block, degenerate spectra included (the M11 log's "argued, not
  proved" item).
* `slice_smul`, `lam_smul` : the slice spectrum `I1WRun.lam` of `u • K` is `u` times that of `K`; `sgap_of_smul`:
  if the birth matrix at the dilated point is `u v •` the one at `x`, then every slice gap scales by `u v`.
* `sliceHomR_of_locGlob` : `SliceHomR` from W1-L `SliceLocOwnR` and W1-G `SliceGlobR` (no domain);
  `locOwn_of_readSet`; `spect_indep_of_sliceHom` (the obstruction at the edge, in Lean form).

**Frozen (FROZEN, not proved).** `SliceLocOwnR` (W1-L; false as typed at left-edge blocks, true on paper after the
repair of `CoreOwnAtP`), `SliceGlobR` (W1-G; true on paper as typed).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QRM11W
open QPFRow QPBXTCCertP QPBXTCCert QPT2Cat

/-! ## 1. `Dfull` is invariant under positive scaling -/

section Scale

open Matrix QPDFull

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem isHermitian_smul_iff {A : Matrix ι ι ℂ} {u : ℝ} (hu : 0 < u) :
    ((u : ℂ) • A).IsHermitian ↔ A.IsHermitian := by
  constructor
  · intro h
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have e : A = ((u⁻¹ : ℝ) : ℂ) • ((u : ℂ) • A) := by
      rw [smul_smul]; push_cast; rw [inv_mul_cancel₀ hu', one_smul]
    rw [e]
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, h.eq]; simp
  · intro h
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, h.eq]; simp

/-- **The sorted eigenvalues scale** (`QUGaugeBorel.eig`, Mathlib's labelling). -/
theorem eig_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {u : ℝ} (hu : 0 < u) (a : ι) :
    QUGaugeBorel.eig ((u : ℂ) • A) a = u * QUGaugeBorel.eig A a := by
  have hA' : ((u : ℂ) • A).IsHermitian := (isHermitian_smul_iff hu).2 hA
  rw [QUGaugeBorel.eig_of hA', QUGaugeBorel.eig_of hA]
  exact SmoothGate.eigenvalues₀_smul hA hu hA' _

theorem eig_smul_eq_iff {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {u : ℝ} (hu : 0 < u) (a b : ι) :
    QUGaugeBorel.eig ((u : ℂ) • A) b = QUGaugeBorel.eig ((u : ℂ) • A) a ↔
      QUGaugeBorel.eig A b = QUGaugeBorel.eig A a := by
  rw [eig_smul hA hu, eig_smul hA hu]
  exact ⟨fun h => mul_left_cancel₀ hu.ne' h, fun h => by rw [h]⟩

theorem facF_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {u : ℝ} (hu : 0 < u) (a b : ι) :
    facF ((u : ℂ) • A) a b = facF A a b := by
  unfold facF
  by_cases h : QUGaugeBorel.eig A b = QUGaugeBorel.eig A a
  · simp only [(eig_smul_eq_iff hA hu a b).2 h, h, ite_true]
  · have h2 : ¬ QUGaugeBorel.eig ((u : ℂ) • A) b = QUGaugeBorel.eig ((u : ℂ) • A) a :=
      fun h' => h ((eig_smul_eq_iff hA hu a b).1 h')
    simp only [h2, h, ite_false]
    unfold QUGaugeBorel.fac
    rw [eig_smul hA hu, eig_smul hA hu]
    have hd : QUGaugeBorel.eig A a - QUGaugeBorel.eig A b ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have e1 : (u : ℂ) • A - (((u * QUGaugeBorel.eig A b : ℝ)) : ℂ) • (1 : Matrix ι ι ℂ) =
        (u : ℂ) • (A - ((QUGaugeBorel.eig A b : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
      rw [smul_sub, smul_smul]; push_cast; ring_nf
    rw [e1, smul_smul]
    congr 1
    have hd' : ((QUGaugeBorel.eig A a : ℂ) - (QUGaugeBorel.eig A b : ℂ)) ≠ 0 := by exact_mod_cast hd
    push_cast
    field_simp

theorem projF_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {u : ℝ} (hu : 0 < u) (a : ι) :
    projF ((u : ℂ) • A) a = projF A a := by
  unfold projF
  have : facF ((u : ℂ) • A) a = facF A a := funext fun b => facF_smul hA hu a b
  rw [this]

theorem gsv_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {u : ℝ} (hu : 0 < u) (a : ι) :
    gsv ((u : ℂ) • A) a = gsv A a := by
  unfold gsv fcol
  rw [projF_smul hA hu]

theorem gsn_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {u : ℝ} (hu : 0 < u) (a : ι) :
    gsn ((u : ℂ) • A) a = gsn A a := by
  unfold gsn fcol
  rw [projF_smul hA hu]

theorem pick_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {u : ℝ} (hu : 0 < u) (a : ι) :
    Pick ((u : ℂ) • A) a = Pick A a := by
  have hz : zpat ((u : ℂ) • A) a = zpat A a := by
    unfold zpat; rw [gsv_smul hA hu]
  have hc : cpat ((u : ℂ) • A) a = cpat A a := by
    funext b
    unfold cpat
    exact propext (eig_smul_eq_iff hA hu a b)
  funext k
  unfold Pick
  rw [hz, hc]

theorem colv_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {u : ℝ} (hu : 0 < u) (a : ι) :
    colv ((u : ℂ) • A) a = colv A a := by
  unfold colv
  rw [pick_smul hA hu, gsn_smul hA hu]

/-- **The frame of `Dfull` is scale invariant** (Hermitian blocks, any spectrum). -/
theorem Wm_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {u : ℝ} (hu : 0 < u) :
    Wm ((u : ℂ) • A) = Wm A := by
  unfold Wm
  have : colv ((u : ℂ) • A) = colv A := funext fun a => colv_smul hA hu a
  rw [this]

/-- **`UFm` is scale invariant on every matrix** (Hermitian or not). -/
theorem UFm_smul (A : Matrix ι ι ℂ) {u : ℝ} (hu : 0 < u) : UFm ((u : ℂ) • A) = UFm A := by
  unfold UFm
  by_cases hA : A.IsHermitian
  · simp only [(isHermitian_smul_iff hu).2 hA, hA, ite_true, Wm_smul hA hu]
  · have h2 : ¬ ((u : ℂ) • A).IsHermitian := fun h => hA ((isHermitian_smul_iff hu).1 h)
    simp only [h2, hA, ite_false]

/-- **`D_full` is scale invariant**: the frame of `u • A` is the frame of `A`, `u > 0`, on every block. -/
theorem Dfull_U_smul {L : ℕ} {Q : Finset (Fin L)} (A : BHFibers.Block Q) {u : ℝ} (hu : 0 < u) :
    ((Dfull L).U Q ((u : ℂ) • A)).val = ((Dfull L).U Q A).val := by
  rw [Dfull_U, Dfull_U]
  exact UFm_smul A hu

end Scale

/-! ## 2. Slice spectra of a scaled birth matrix -/

section Slice

variable {L : ℕ}

theorem slice_smul (B : Finset (Fin L)) (K : Op L) (u : ℂ) (e : BHFibers.Outside B) :
    BHFibers.slice B (u • K) e = u • BHFibers.slice B K e := by
  unfold BHFibers.slice
  rfl

/-- **The slice spectrum scales**: `λ^y(u • K) = u λ^y(K)`, `u > 0`. -/
theorem lam_smul (K : Op L) (B S : Finset (Fin L)) (y : I1FEmb.Cfg (S \ B)) {u : ℝ} (hu : 0 < u)
    (a : BHFibers.Inside B) :
    I1WRun.lam ((u : ℂ) • K) B S y a = u * I1WRun.lam K B S y a := by
  unfold I1WRun.lam
  rw [slice_smul]
  by_cases h : (BHFibers.slice B K (I1WRun.ctxOut B S y)).IsHermitian
  · have h' := (isHermitian_smul_iff hu).2 h
    simp only [h', h, dite_true]
    exact SmoothGate.eigenvalues₀_smul h hu h' _
  · have h' : ¬ ((u : ℂ) • BHFibers.slice B K (I1WRun.ctxOut B S y)).IsHermitian :=
      fun hh => h ((isHermitian_smul_iff hu).1 hh)
    simp only [h', h, dite_false, mul_zero]

/-- **A slice gap scales with its birth matrix**: the reduction of W1b to the operator identity
`K_B(dil x) = u_v • K_B(x)`. -/
theorem sgap_of_smul (T : T2Par) (F : RuleFam) (γ : ℝ) (e : CD.Key) (c : T2Class) (h : KRow)
    (b : PX.FH.BirthRec) (x x' : crd (QuC e) → ℝ) {u : ℝ} (hu : 0 < u)
    (hK : birthOp (W (rowII T F γ L e c h) x').P (zG (rowII T F γ L e c h) x' b.k) b.C b.B =
      (u : ℂ) • birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.k) b.C b.B)
    (y : I1FEmb.Cfg (clip L b.S \ clip L b.B)) (a a' : BHFibers.Inside (clip L b.B)) :
    QRM11.sgap T F γ L e c h b x' y a a' = u * QRM11.sgap T F γ L e c h b x y a a' := by
  unfold QRM11.sgap
  rw [hK, lam_smul _ _ _ _ hu, lam_smul _ _ _ _ hu]
  ring

end Slice

/-! ## 3. The edge spectator: `(−1, 2)` is in no block of an admissible plan -/

section Edge

open QPBXTCCertP QPBXTCCert

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- Every site of a birth box is `≥ 0` (the box is cut to `Λ = [0, L)`). -/
theorem bbox_nonneg (k : ℕ) (S : PP.Iv) {x : ℤ} (hx : x ∈ QUBxRowsRef.bbox F γ L k S) : 0 ≤ x := by
  unfold QUBxRowsRef.bbox I1WRun.boxS at hx
  simp only [Birth.Geometry.Ival.sites, Finset.mem_Icc] at hx
  rw [QPKeys.boxOf_lo] at hx
  have := le_max_right ((S.lo : ℤ) - ((F.bp.Kcmp * (F.P γ).a (k + 1) +
    (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3) : ℕ) : ℤ)) 0
  omega

/-- **The own block of a row is a free site (channel `0`) or the sites of a core box.** -/
theorem own_cases {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    (hA : AdmP G P) (w : Fin c.rows.length) (k : crd (QuC e))
    (hk : P.d.pivot (P.d.group w) k = some w) :
    k.1.2 = 0 ∨ ∃ b, CoreOwnAtP G P w b ∧ (k.1.1 ∈ QUBxRowsRef.bbox F γ L b.k b.S ∨
      (k.1 = ((-1 : ℤ), 2) ∧ (0 : ℤ) ∈ QUBxRowsRef.bbox F γ L b.k b.S)) := by
  rcases (hA.1 w).1 with ⟨s, a, -, -, -, hiff, -⟩ | ⟨b, hb⟩
  · left
    rw [(hiff k).1 hk]
  · right
    exact ⟨b, hb, (hb.2.2.2.2.1 k).1 hk⟩

/-- **Spectators of an admissible plan.** A coordinate at a site `< 0` that is not a field coordinate
(channel `≠ 0`) lies in no block of any group: it is a spectator (`pivot = none`) of every group.
In particular the left boundary bond of the volume, `(−1, 2)` (present in `crd (QuC e)` at keys with
`lo e = −1`), is never dilated by `dilB`. -/
theorem pivot_edge_none {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    (hA : AdmP G P) (j : Fin P.d.groups) (k : crd (QuC e)) (hneg : k.1.1 < 0) (hch : k.1.2 ≠ 0)
    (hE : k.1 ≠ ((-1 : ℤ), 2)) :
    P.d.pivot j k = none := by
  cases hp : P.d.pivot j k with
  | none => rfl
  | some w =>
    exfalso
    have hg : P.d.group w = j := P.hblk j k w hp
    rw [← hg] at hp
    rcases own_cases hA w k hp with h0 | ⟨b, -, hb | ⟨hk, -⟩⟩
    · exact hch h0
    · have := bbox_nonneg (F := F) (γ := γ) (L := L) b.k b.S hb
      omega
    · exact hE hk

/-- **After R1, `J_{−1}` is owned only at the left end**: if the left boundary bond `(−1, 2)` is a pivot
coordinate of row `w` in an admissible plan, then `w` has a core own block whose box contains site `0`. (Before
R1 it was a spectator of every group, so every joint dilation fixed it; that is the obstruction of the log.) -/
theorem edge_pivot_core {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    (hA : AdmP G P) (w : Fin c.rows.length) (k : crd (QuC e)) (hk : k.1 = ((-1 : ℤ), 2))
    (hp : P.d.pivot (P.d.group w) k = some w) :
    ∃ b, CoreOwnAtP G P w b ∧ (0 : ℤ) ∈ QUBxRowsRef.bbox F γ L b.k b.S := by
  rcases own_cases hA w k hp with h0 | ⟨b, hb, hm | ⟨-, h0⟩⟩
  · rw [hk] at h0; exact absurd h0 (by decide)
  · have := bbox_nonneg (F := F) (γ := γ) (L := L) b.k b.S hm
    rw [hk] at this; norm_num at this
  · exact ⟨b, hb, h0⟩

end Edge

/-! ## 4. A second sufficient split of SLICE-HOM: own-block locality + equivariance under the FULL dilation

`SliceHomR` asks `sgap (dilB u x) = u_v · sgap x`. Write `t • x` for the dilation of EVERY coordinate of the
class sample `crd (QuC e)`. Then
* `dilB u x` and `u_v • x` agree on the own block of `v`, so `SliceLocOwnR` (W1-L: the slice gaps read only the
  own block) gives `sgap (dilB u x) = sgap (u_v • x)`;
* `SliceGlobR` (W1-G: the slice gaps are homogeneous of degree one under the full dilation) gives
  `sgap (u_v • x) = u_v · sgap x`.

Neither leaf has a domain. W1-G does not mention the plan's blocks at all; it is the "every operation has degree
0 or 1" statement (`Dfull_U_smul`, `lam_smul`, `sgap_of_smul` are its pieces), and it is TRUE AS TYPED on paper
at every block, edge included (`(−1, 2)` is a coordinate of the class sample and is scaled by `t • x`).
W1-L is FALSE AS TYPED at the left end of the volume (it requires that `sgap` not read `J_{−1}`, a spectator,
`pivot_edge_none`) and true after the repair of `CoreOwnAtP` (log §3). -/

section Split2

open QPBXTCCertP QPBXTCCert

variable (T : T2Par) (F : RuleFam) (γ : ℝ)

/-- **W1-L, own-block locality** (FROZEN; false as typed at left-edge blocks, see the log; true on paper after the
repair): at a safe core own block the slice gaps of `b` in row `v`'s run are equal at any two samples that agree on
the own block of `v` (nothing is asked of the spectators or of the other blocks). -/
def SliceLocOwnR (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b → ∀ x x' : crd (QuC e) → ℝ,
      (∀ k, P.d.pivot (P.d.group v) k = some v → x k = x' k) →
        ∀ y a a', QRM11.sgap T F γ L e c (c.rows.get v) b x y a a' =
          QRM11.sgap T F γ L e c (c.rows.get v) b x' y a a'

/-- **W1-G, equivariance under the full dilation** (FROZEN; true on paper as typed): at a safe core own block,
`B` has a site in `Λ`, and the slice gaps of `b` in row `v`'s run are homogeneous of degree one under the
dilation of all coordinates of the class sample. No domain. -/
def SliceGlobR (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b → (clip L b.B).Nonempty ∧
      ∀ x : crd (QuC e) → ℝ, ∀ t : ℝ, 0 < t →
        ∀ y a a', QRM11.sgap T F γ L e c (c.rows.get v) b (t • x) y a a' =
          t * QRM11.sgap T F γ L e c (c.rows.get v) b x y a a'

variable {T F γ}

/-- **SLICE-HOM from W1-L and W1-G** (no domain used). -/
theorem sliceHomR_of_locGlob {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} (hL : SliceLocOwnR T F γ G C dstar L e n c) (hG : SliceGlobR T F γ G C dstar L e n c) :
    QRM11.SliceHomR T F γ G C dstar L e n c := by
  intro P hP v b hb
  obtain ⟨hne, hG'⟩ := hG P hP v b hb
  refine ⟨hne, fun x _ u hu _ y a a' => ?_⟩
  rw [hL P hP v b hb (ImbrieModel.SLRows.dilB (P.d.pivot (P.d.group v)) u x) (u v • x) (fun k hk => ?_)]
  · exact hG' x (u v) (hu v) y a a'
  · unfold ImbrieModel.SLRows.dilB
    rw [hk]
    simp

/-- **W1-L at a block whose own block covers the read set.** If the slice gaps of `b` read only the coordinates
of a set `R` (any two samples agreeing on `R` give the same gaps) and `R` lies in the own block, then W1-L holds at
`(v, b)`. The repair of `CoreOwnAtP` is exactly what makes `R` (the paper's radial box of `K_B`, which contains
`(−1, 2)` at the left end of the volume) a subset of the own block. -/
theorem locOwn_of_readSet {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (b : PX.FH.BirthRec)
    (R : Set (crd (QuC e)))
    (hR : ∀ x x' : crd (QuC e) → ℝ, (∀ k ∈ R, x k = x' k) → ∀ y a a',
      QRM11.sgap T F γ L e c (c.rows.get v) b x y a a' = QRM11.sgap T F γ L e c (c.rows.get v) b x' y a a')
    (hsub : ∀ k ∈ R, P.d.pivot (P.d.group v) k = some v) (x x' : crd (QuC e) → ℝ)
    (hx : ∀ k, P.d.pivot (P.d.group v) k = some v → x k = x' k) (y : I1FEmb.Cfg (clip L b.S \ clip L b.B))
    (a a' : BHFibers.Inside (clip L b.B)) :
    QRM11.sgap T F γ L e c (c.rows.get v) b x y a a' = QRM11.sgap T F γ L e c (c.rows.get v) b x' y a a' :=
  hR x x' (fun k hk => hx k (hsub k hk)) y a a'

/-- **The obstruction, exactly.** Under W1-G (true on paper), SLICE-HOM at a block forces the slice gaps to be
unchanged when the SPECTATORS alone are rescaled: with `u ≡ t`, `dilB u x` and `t • x` differ only on the
coordinates outside every block of the group, and `(−1, 2)` is one of them (`pivot_edge_none`). So at a block whose
`K_B` reads `J_{−1}` (left end of the volume, `0 ∈ B`, the bare atom `J_{−1} Z_0`), SLICE-HOM fails. -/
theorem spect_indep_of_sliceHom {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} (hS : QRM11.SliceHomR T F γ G C dstar L e n c) (hG : SliceGlobR T F γ G C dstar L e n c)
    (P : Plan T F γ L e n c C dstar) (hP : AdmP G P) (v : Fin c.rows.length) (b : PX.FH.BirthRec)
    (hb : CoreOwnAtP G P v b) (x : crd (QuC e) → ℝ) (hx : x ∈ QPGateL.domRGap T F γ L e c) (t : ℝ) (ht : 0 < t)
    (hx' : ImbrieModel.SLRows.dilB (P.d.pivot (P.d.group v)) (fun _ => t) x ∈ QPGateL.domRGap T F γ L e c)
    (y : I1FEmb.Cfg (clip L b.S \ clip L b.B)) (a a' : BHFibers.Inside (clip L b.B)) :
    QRM11.sgap T F γ L e c (c.rows.get v) b
        (ImbrieModel.SLRows.dilB (P.d.pivot (P.d.group v)) (fun _ => t) x) y a a' =
      QRM11.sgap T F γ L e c (c.rows.get v) b (t • x) y a a' := by
  rw [(hS P hP v b hb).2 x hx (fun _ => t) (fun _ => ht) hx' y a a', (hG P hP v b hb).2 x t ht y a a']

end Split2

end QRM11W
