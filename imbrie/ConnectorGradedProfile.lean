import imbrie.ConnectorGradedSurrogateLocality
import imbrie.ConnectorGradedAmplitude

/-! # The connector-graded run with one threshold pair per rotation

The tests `CPass ε κ α` of `ConnectorGradedRun.lean` use one floor exponent and one
amplitude exponent for all rotations. Here rotation `j` is tested with its own pair:

* floor base `η j`: `η_j ^ deg i ≤ |dw …|` in every context window (natural power);
* amplitude cap `A j`: `|shell| ≤ A_j ^ grade` (natural power), not tied to `η j`.

`PPass η A` is that test for one state (`ppass_iff_floor_amp`: it is
`Amplitude.CFloor η ∧ Amplitude.CAmp A 1`; `cpass_iff_ppass`: `CPass ε κ α` is
`PPass (ε^κ) (ε^α)`). `ppassing γ ω o L N η A k` tests rotation `j < k` with
`(η j, A j)`; `ppassing_const` recovers `cpassing`. The run itself (`csnapshot`,
`cfamily`, `cadvance`) does not depend on thresholds and is not redefined.

* Exactness (`pexact_run`): on `ppassing … k` with `0 < η j` for `j < k`, the snapshot is
  the rotated box Hamiltonian. Only nonzero window divisors are used.
* Surrogate (`psnap`): the shell of rotation `j` is
  `cap (A_j^grade) (num · coefWith (floorInv (η_j^deg/2)) …)` (`pcappedShell`).
  `psnap_const`: for `η j = ε^κ`, `A j = ε^α` it is `Surrogate.snap ε κ α` (definitionally).
  `psnap_agrees`: on `ppassing` (with `0 < η j`, `0 < A j` for `j < k`) it is `csnapshot`.
* Values at every sample (`prows_value`): rows and atoms of `psnap … k` are `≤ θ^degree`
  whenever `|γ| ≤ θ`, `6·A j ≤ θ` for all `j < k` and `0 < A j` for `j < k`. No
  monotonicity is needed for this; with nondecreasing caps (`prows_value_mono`) one may take
  `θ = max |γ| (6·A k)`.
* Structure (`psnap_good`, `psnap_live`) and field locality (`pfield_locality`): need only
  `0 < A j` (the floor bases may be arbitrary).
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction
namespace ImbrieModel.GraphRotation.ConnectorGraded.Prof
open ImbrieModel.GraphRotation.ConnectorGraded.Positive GraphFloorResponse Bounds
open GraphPhysicalClasses
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-! ## The tests -/

/-- Floor with base `η` (natural power of the degree) in every context window, and cap `A`
(natural power of the grade) on every shell, at every row with nonzero numerator. -/
def PPass (η A : ℝ) (F : CFamily L) (hi : ℕ) (X : CState F N) : Prop :=
  ∀ (i : Principal F hi) t, X.rows i.val t ≠ 0 →
    (∀ l r, l ≤ F.left i.val → F.right i.val ≤ r →
      η ^ F.degree i.val ≤ |dw X.con (F.flip i.val) t l r|) ∧
    ∀ σ : ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val),
      |shellRows F hi X ⟨i,σ⟩ t| ≤ A ^ (shells F hi).degree ⟨i,σ⟩

/-- `PPass` is the floor `Amplitude.CFloor` and the amplitude half `Amplitude.CAmp A 1`. -/
theorem ppass_iff_floor_amp {η A : ℝ} (hA : 0 ≤ A) {F : CFamily L} {hi : ℕ} {X : CState F N} :
    PPass η A F hi X ↔ Amplitude.CFloor η F hi X ∧ Amplitude.CAmp A 1 F hi X := by
  constructor
  · intro pass
    refine ⟨fun i t hn => (pass i t hn).1, fun i t hn σ => ?_⟩
    rw [rpow_nat hA, Real.rpow_one]
    exact (pass i t hn).2 σ
  · rintro ⟨fl, amp⟩ i t hn
    refine ⟨fl i t hn, fun σ => ?_⟩
    have := amp i t hn σ
    rwa [rpow_nat hA, Real.rpow_one] at this

/-- `CPass ε κ α` is `PPass (ε^κ) (ε^α)`. -/
theorem cpass_iff_ppass {ε κ α : ℝ} (he : 0 ≤ ε) {F : CFamily L} {hi : ℕ} {X : CState F N} :
    CPass ε κ α F hi X ↔ PPass (ε ^ κ) (ε ^ α) F hi X := by
  unfold CPass PPass
  simp only [rpow_nat he]

section Run
variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- Rotation `j < k` passes its tests with floor base `η j` and cap `A j`. -/
def ppassing (η A : ℕ → ℝ) : ℕ → Prop
  | 0 => True
  | k+1 => ppassing η A k ∧
      PPass (η k) (A k) (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k)

/-- **Constant profiles give `cpassing`.** -/
theorem ppassing_const {ε κ α : ℝ} (he : 0 ≤ ε) (k : ℕ) :
    ppassing γ ω o L N (fun _ => ε ^ κ) (fun _ => ε ^ α) k ↔ cpassing γ ω o L N ε κ α k := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    change _ ∧ _ ↔ _ ∧ _
    rw [ih, cpass_iff_ppass he]

end Run

/-! ## Exactness -/

/-- The shells add up to the generators when every window divisor used is nonzero. -/
theorem shells_total_of_dw {hi : ℕ} {F : CFamily L} {X : CState F N}
    (nz : ∀ (i : Principal F hi) t, X.rows i.val t ≠ 0 → ∀ l r, l ≤ F.left i.val →
      F.right i.val ≤ r → dw X.con (F.flip i.val) t l r ≠ 0) :
    (shells F hi).total (shellRows F hi X) =
      (generators F.toFamily hi).total (genRows F.toFamily hi physical X.energy X.rows) := by
  unfold Family.total
  change (∑ p : (i : Principal F hi) × ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val),
    op (F.flip p.1.val) (shellRows F hi X p)) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  refine (op_sum (F.flip i.val) (fun σ t => shellRows F hi X ⟨i,σ⟩ t)).symm.trans ?_
  change _ = op (F.flip i.val) _
  congr 1
  funext t
  exact shell_identity X.con (F.flip i.val) (X.rows i.val) (F.left i.val) (F.right i.val) t
    (fun hn l r hl hr => nz i t hn l r hl hr)

theorem ppass_dw {η A : ℝ} (hη : 0 < η) {F : CFamily L} {hi : ℕ} {X : CState F N}
    (pass : PPass η A F hi X) (i : Principal F hi) (t : Config L) (hn : X.rows i.val t ≠ 0)
    (l r : ℕ) (hl : l ≤ F.left i.val) (hr : F.right i.val ≤ r) :
    dw X.con (F.flip i.val) t l r ≠ 0 :=
  abs_pos.mp ((pow_pos hη _).trans_le ((pass i t hn).1 l r hl hr))

/-- **One exact rotation**, from nonzero window divisors. -/
theorem cadvance_exact_of_dw (F : CFamily L) (lo hi : ℕ) (pos : 1 ≤ lo)
    (h : Lower F.toFamily lo) (X : CState F N)
    (nz : ∀ (i : Principal F hi) t, X.rows i.val t ≠ 0 → ∀ l r, l ≤ F.left i.val →
      F.right i.val ≤ r → dw X.con (F.flip i.val) t l r ≠ 0) :
    (cadvance F lo hi pos h X).value = crotation F hi X X.value := by
  let G := shells F hi
  let g := shellRows F hi X
  let S := G.total g
  let a (j : ℕ) := (layer G F.toFamily (j+1)).total
    (layerRows G F.toFamily g (weighted F.toFamily hi (j+1) X.rows) (j+1))
  have hS : S = _ := shells_total_of_dw nz
  have gnz : ∀ (i : (generators F.toFamily hi).Label) s, X.rows i.val s ≠ 0 →
      gap X.energy (F.flip i.val) s ≠ 0 := by
    intro i s hn
    have := nz i s hn 0 (F.right i.val + L) (Nat.zero_le _) (Nat.le_add_right _ _)
    rwa [dw, reset_all (by omega)] at this
  have series := series_with gnz G g hS
  have rest := ((hasSum_nat_add_iff' N).mpr series).tsum_eq
  have en := cadvance_energy F lo hi pos h X
  unfold crotation
  rw [← hS]
  change diag (cadvance F lo hi pos h X).energy +
      (outgoingWith F.toFamily G hi N).total (outgoingRowsWith F.toFamily G hi N g X.rows) +
      ((∑' j, a (j+N)) + NormedSpace.exp S * X.tail.value * NormedSpace.exp (-S)) =
    NormedSpace.exp S * (diag X.energy + F.total X.rows + X.tail.value) * NormedSpace.exp (-S)
  rw [en]
  conv_rhs => rw [mul_add, add_mul]
  rw [outgoingWith_total, rest]
  change _ + (_ + ∑ i ∈ Finset.range N, a i) +
    (_ - (_ + _) - (∑ i ∈ Finset.range N, a i) + _) = _
  abel

/-- **Exactness with a profile.** On `ppassing … k`, with positive floor bases at the
rotations `j < k`, the snapshot is the box Hamiltonian conjugated by the physical
generators of every rotation so far. The caps play no role. -/
theorem pexact_run (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ) {η A : ℕ → ℝ} (k : ℕ)
    (hη : ∀ j < k, 0 < η j) (hp : ppassing γ ω o L N η A k) :
    (csnapshot γ ω o L N k).value = crotatedBox γ ω o L N k := by
  induction k with
  | zero => exact cinitial_value γ ω o L N
  | succ k ih =>
    exact (cadvance_exact_of_dw _ _ _ (cut_pos k) (clower L N k) _
      (ppass_dw (hη k (by omega)) hp.2)).trans
      (congrArg (crotation _ _ _) (ih (fun j hj => hη j (by omega)) hp.1))

/-! ## The surrogate with a profile -/

/-- Floor `η^deg/2` on every window inverse, cap `A^grade` on the whole shell. -/
def pcappedShell (η A : ℝ) (F : CFamily L) (hi : ℕ) (X : CState F N) : Rows (shells F hi) :=
  fun q t => cap (A ^ (shells F hi).degree q) (X.rows q.1.val t *
    coefWith (floorInv (η ^ F.degree q.1.val / 2)) X.con
      (F.flip q.1.val) (F.left q.1.val) (F.right q.1.val) t q.2)

/-- The surrogate run: rotation `k` uses floor base `η k` and cap `A k`. -/
def psnap (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ) :
    (k : ℕ) → CState (cfamily L N k) N
  | 0 => cinitial γ ω o L N
  | k+1 =>
    let X := psnap η A γ ω o L N k
    advanceWith _ _ _ (cut_pos k) (clower L N k) X (pcappedShell (η k) (A k) _ (cut (k+1)) X)

/-- **Constant profiles give the old surrogate**, definitionally. -/
theorem psnap_const (ε κ α γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) :
    psnap (fun _ => ε ^ κ) (fun _ => ε ^ α) γ ω o L N k = Surrogate.snap ε κ α γ ω o L N k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [psnap, Surrogate.snap, ← ih]
    rfl

/-- For positive thresholds the profile shell is an old capped shell with
`ε = e`, `κ = log η`, `α = log A`. This lets one-state lemmas of
`ConnectorGradedSurrogate*.lean` be applied. -/
theorem pcappedShell_eq_capped {η A : ℝ} (hη : 0 < η) (hA : 0 < A) (F : CFamily L) (hi : ℕ)
    (X : CState F N) :
    pcappedShell η A F hi X =
      Surrogate.cappedShell (Real.exp 1) (Real.log η) (Real.log A) F hi X := by
  unfold pcappedShell Surrogate.cappedShell
  rw [Real.exp_one_rpow, Real.exp_one_rpow, Real.exp_log hη, Real.exp_log hA]

theorem pcappedShell_eq_shell {η A : ℝ} (hA : 0 < A) {F : CFamily L} {hi : ℕ} (X : CState F N)
    (q : (shells F hi).Label) (t : Config L) (hη : 0 < η)
    (floor : X.rows q.1.val t ≠ 0 → ∀ l r, l ≤ F.left q.1.val → F.right q.1.val ≤ r →
      η ^ F.degree q.1.val / 2 ≤ |dw X.con (F.flip q.1.val) t l r|)
    (amp : X.rows q.1.val t ≠ 0 → |shellRows F hi X q t| ≤ A ^ (shells F hi).degree q) :
    pcappedShell η A F hi X q t = shellRows F hi X q t := by
  have pos := pow_pos hA ((shells F hi).degree q)
  unfold pcappedShell
  by_cases hn : X.rows q.1.val t = 0
  · simp only [shellRows, shell, hn, zero_mul]
    exact cap_eq pos (by simpa using pos.le)
  rw [coefWith_floor _ _ _ _ le_rfl (by positivity) t (floor hn), ← coef_eq]
  exact cap_eq pos (amp hn)

/-- **The surrogate is the run on the pass event.** -/
theorem psnap_agrees {η A : ℕ → ℝ} (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ)
    (hη : ∀ j < k, 0 < η j) (hA : ∀ j < k, 0 < A j) (pass : ppassing γ ω o L N η A k) :
    psnap η A γ ω o L N k = csnapshot γ ω o L N k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [psnap, csnapshot, ih (fun j hj => hη j (by omega)) (fun j hj => hA j (by omega)) pass.1,
      cadvance_eq]
    congr 1
    funext q t
    apply pcappedShell_eq_shell (hA k (by omega)) _ q t (hη k (by omega))
    · intro hn l r hl hr
      have h := (pass.2 q.1 t hn).1 l r hl hr
      have := pow_pos (hη k (by omega)) ((cfamily L N k).degree q.1.val)
      exact le_trans (half_le_self this.le) h
    · exact fun hn => (pass.2 q.1 t hn).2 q.2

theorem psnap_continuous (η A : ℕ → ℝ) (γ : ℝ) (o : ℤ) (L N k : ℕ) :
    (∀ c s, Continuous fun ω => (psnap η A γ ω o L N k).con c s) ∧
      ∀ i s, Continuous fun ω => (psnap η A γ ω o L N k).rows i s := by
  induction k with
  | zero =>
    constructor
    · rintro (_ | Y) s
      · change Continuous (fun ω => bareEnergy ω o s)
        unfold bareEnergy field bond
        fun_prop
      · exact Empty.elim Y
    · intro i _
      change Continuous (fun ω => γ * transverse ω (o+i.val))
      unfold transverse
      fun_prop
  | succ k ih =>
    exact advanceWith_continuous (pos := cut_pos k) (h := clower L N k)
      (fun ω => psnap η A γ ω o L N k)
      (fun ω => pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k))
      ih.1 ih.2
      (fun p s => (cap_smooth _).continuous.comp ((ih.2 _ s).mul (coefWith_continuous _ _ _ _ _
        (GraphFloorResponse.floorInv_smooth _).continuous ih.1 _)))

/-! ## Values at every sample -/

theorem pshell_value {F : CFamily L} {η A : ℝ} (hA : 0 < A) (hi : ℕ)
    (X : CState F N) (q : (shells F hi).Label) (t : Config L) (hd : 1 ≤ (shells F hi).degree q) :
    |pcappedShell η A F hi X q t| ≤ (3 * A) ^ (shells F hi).degree q := by
  refine (cap_bounds (pow_pos hA _) _).1.trans ?_
  rw [mul_pow]
  gcongr
  calc (3:ℝ) = 3 ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd

section Values
variable {η A : ℕ → ℝ} {γ θ : ℝ} (ω : Disorder) (o : ℤ) (L N : ℕ)
    (hγ : |γ| ≤ θ) (hω : ∀ z, |transverse ω z| ≤ 1)

include hγ hω

/-- **Values at every sample, per-rotation caps.** If `|γ| ≤ θ` and `2·(3·A j) ≤ θ`,
`0 < A j` for every rotation `j < k`, every row and every atom of `psnap … k` is at most
`θ^degree`. No pass event, no floor, no monotonicity of the caps. -/
theorem prows_value (k : ℕ) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ) (hA : ∀ j < k, 0 < A j) :
    (∀ (i : (cfamily L N k).Label) (t : Config L),
      |(psnap η A γ ω o L N k).rows i t| ≤ θ ^ (cfamily L N k).degree i) ∧
    (∀ (Y : (cfamily L N k).atoms.Label) (t : Config L),
      |(psnap η A γ ω o L N k).atomRows Y t| ≤ θ ^ (cfamily L N k).atoms.degree Y) := by
  induction k with
  | zero =>
    refine ⟨fun i t => ?_, fun Y => Empty.elim Y⟩
    change |γ * transverse ω (o + i.val)| ≤ θ ^ 1
    rw [abs_mul, pow_one]
    simpa using mul_le_mul hγ (hω _) (abs_nonneg _) ((abs_nonneg _).trans hγ)
  | succ k ih =>
    obtain ⟨hrow, hatom⟩ := ih (fun j hj => hθ j (by omega)) (fun j hj => hA j (by omega))
    let F := cfamily L N k
    let X := psnap η A γ ω o L N k
    let hi := cut (k+1)
    have Ak := hA k (by omega)
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨j,c⟩) t
      · exact hrow i.val t
      · have hd := fun q => (cut_pos k).trans (shells_lower F _ hi (clower L N k) q)
        have b := layer_bound (shells F hi) F.toFamily (pcappedShell (η k) (A k) F hi X) X.rows
          (fun i => weight (accepted F.toFamily hi i) (j.val+1)) (fun i => θ ^ F.degree i)
          (show 0 ≤ 3 * A k by positivity) hd (fun q s => pshell_value Ak hi X q s (hd q))
          hrow (j.val+1) (fun i => weight_le _ _) c t
        refine b.trans ?_
        change _ ≤ θ ^ (F.degree c.val.1 + (c.val.2.map (shells F hi).degree).sum)
        rw [pow_add]
        have θ0 : 0 ≤ θ := (abs_nonneg γ).trans hγ
        gcongr
        exact hθ k (by omega)
    · rintro (Y | i) t
      · exact hatom Y t
      · exact hrow i.val t

/-- **Values with nondecreasing caps.** With `A` monotone and positive, one base
`θ = max |γ| (6·A k)` serves all rows and atoms present at rotation `k`. -/
theorem prows_value_mono (hAm : Monotone A) (hA : ∀ j, 0 < A j) (k : ℕ) :
    (∀ (i : (cfamily L N k).Label) (t : Config L),
      |(psnap η A γ ω o L N k).rows i t| ≤ (max θ (2 * (3 * A k))) ^ (cfamily L N k).degree i) ∧
    (∀ (Y : (cfamily L N k).atoms.Label) (t : Config L),
      |(psnap η A γ ω o L N k).atomRows Y t| ≤
        (max θ (2 * (3 * A k))) ^ (cfamily L N k).atoms.degree Y) :=
  prows_value ω o L N (hγ.trans (le_max_left _ _)) hω k
    (fun j hj => (by have := hAm hj.le; linarith : 2 * (3 * A j) ≤ 2 * (3 * A k)).trans
      (le_max_right _ _))
    (fun j _ => hA j)

end Values

/-! ## Structure at every sample -/

section Geometry
variable {η A : ℝ} {ω : Disorder} {o : ℤ} {F : CFamily L} {X : CState F N}

/-- A nonzero surrogate shell has a nonzero physical shell at the same state. -/
theorem pphysical_ne (hA : 0 < A) (hi : ℕ) (q : (shells F hi).Label) (t : Config L)
    (ne : pcappedShell η A F hi X q t ≠ 0) : shellRows F hi X q t ≠ 0 := by
  obtain ⟨i, idx⟩ := q
  have cz (s : ℝ) (hs : 0 < s) : cap s 0 = 0 := cap_eq hs (by simpa using hs.le)
  contrapose! ne
  unfold pcappedShell
  apply Eq.trans _ (cz (A ^ (shells F hi).degree ⟨i,idx⟩) (by positivity))
  congr 1
  simp only [shellRows, shell, coef_eq] at ne
  rcases mul_eq_zero.mp ne with hn | hc
  · simp [hn]
  · apply mul_eq_zero_of_right
    rcases idx with _ | ⟨x,Y⟩ | ⟨j,Y⟩ | ⟨x,j,Y⟩ | ⟨x,j,Y,Z⟩ | ⟨x,j,Y,Z⟩ <;>
      simp only [coefWith, mul_eq_zero, inv_eq_zero, neg_eq_zero] at hc ⊢ <;>
      grind [floorInv_at_zero]

theorem pshell_reads_spin (hi : ℕ) (hG : Good ω o F X) (q : (shells F hi).Label) :
    IntervalGraded.Reads (seg (shellLeft F hi q) (shellRight F hi q))
      (pcappedShell η A F hi X q) := by
  obtain ⟨i, idx⟩ := q
  intro t t' agree
  let a := F.flip i.val
  let l₀ := F.left i.val
  let r₀ := F.right i.val
  let wl := (idx.window l₀ r₀).1
  let wr := (idx.window l₀ r₀).2
  have hdw (l r : ℕ) (hl : wl ≤ l) (hr : r ≤ wr) :
      dw X.con a t l r = dw X.con a t' l r := by unfold dw; rw [reset_agree hl hr agree]
  have hdc (c : Con F) (l r : ℕ) (hl : wl ≤ l) (hr : r ≤ wr) :
      dc X.con a t c l r = dc X.con a t' c l r := by unfold dc; rw [reset_agree hl hr agree]
  have inner := window_in (r₀ := r₀) idx le_rfl
  have hn := hG.reads i.val t t' (fun z hz => agree z (mem_seg.mpr
    ⟨inner.1.trans (mem_seg.mp hz).1, (mem_seg.mp hz).2.trans inner.2⟩))
  unfold pcappedShell
  rw [hn]
  congr 2
  change coefWith _ X.con a l₀ r₀ t idx = coefWith _ X.con a l₀ r₀ t' idx
  rcases idx with _ | ⟨x,_⟩ | ⟨j,_⟩ | ⟨x,j,_⟩ | ⟨x,j,_,_⟩ | ⟨x,j,_,_⟩ <;>
    simp only [wl,wr,ShellIdx.window] at hdw hdc <;>
    (try have := x.isLt) <;> simp (disch := omega) only [coefWith,lch,rch,hdw,hdc]

theorem ppieces (hG : Good ω o F X) (hi : ℕ) :
    Pieces F.toFamily (shells F hi) F.left F.right (shellLeft F hi) (shellRight F hi)
      X.rows (pcappedShell η A F hi X) :=
  { shells_pieces hG hi with greads := pshell_reads_spin hi hG }

theorem pgood_step (hA : 0 < A) (hG : Good ω o F X) (lo hi : ℕ) (pos : 1 ≤ lo)
    (h : Lower F.toFamily lo) :
    Good ω o (cnext F hi N) (advanceWith F lo hi pos h X (pcappedShell η A F hi X)) where
  bare := hG.bare
  order
    | .inl i => hG.order i.val
    | .inr ⟨_, c⟩ => key_order (ppieces (η := η) (A := A) hG hi) _ c
  buffer
    | .inl i => hG.buffer i.val
    | .inr ⟨_, c⟩ => key_mask (ppieces (η := η) (A := A) hG hi) _ c
  reads
    | .inl i => hG.reads i.val
    | .inr ⟨j, c⟩ => key_reads (ppieces (η := η) (A := A) hG hi)
        (fun i => weight (accepted F.toFamily hi i) (j.val+1)) _ c
  span
    | .inl i, ne => hG.span i.val ne
    | .inr ⟨j, c⟩, ⟨s, ne⟩ => (key_span (ppieces (η := η) (A := A) hG hi) hG.span
        (fun q ⟨t, ht⟩ => shells_span hG hi q ⟨t, pphysical_ne hA hi q t ht⟩)
        (fun i => weight (accepted F.toFamily hi i) (j.val+1)) _ c s ne).2
  atomReads
    | .inl Y => hG.atomReads Y
    | .inr i => hG.reads i.val
  atomSpan
    | .inl Y, ne => hG.atomSpan Y ne
    | .inr i, ne => hG.span i.val ne

end Geometry

/-- **The structural invariant at every sample.** Only positive caps are used. -/
theorem psnap_good {η A : ℕ → ℝ} (hA : ∀ j, 0 < A j) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (L N k : ℕ) : Good ω o (cfamily L N k) (psnap η A γ ω o L N k) := by
  induction k with
  | zero => exact good_initial γ ω o L N
  | succ k ih => exact pgood_step (hA k) ih _ _ (cut_pos k) (clower L N k)

open ImbrieModel.GraphRotation.ConnectorGraded.Count

/-- **Nonzero surrogate rows and atoms are live.** -/
theorem psnap_live {η A : ℕ → ℝ} (hA : ∀ j, 0 < A j) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (L N k : ℕ) :
    (∀ i, (∃ t, (psnap η A γ ω o L N k).rows i t ≠ 0) → Live L N k i) ∧
    (∀ Y, (∃ t, (psnap η A γ ω o L N k).atomRows Y t ≠ 0) → LiveAtom L N k Y) := by
  induction k with
  | zero => exact ⟨fun _ _ => trivial, fun Y => Empty.elim (Y : Empty)⟩
  | succ k ih =>
    have hG := psnap_good hA γ ω o L N k (η := η)
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨j,c⟩) ⟨t, ne⟩
      · exact ih.1 i.val ⟨t, ne⟩
      · have kn := key_nonzero (ppieces (η := η k) (A := A k) hG (cut (k+1)))
          (fun i => weight (accepted (cfamily L N k).toFamily (cut (k+1)) i) (j.val+1)) _ c t ne
        refine ⟨ih.1 _ kn.1, ?_, (psnap_good hA γ ω o L N (k+1)).span (.inr ⟨j,c⟩) ⟨t,ne⟩⟩
        intro q hq
        obtain ⟨s,hs⟩ := kn.2.1 q hq
        exact shell_live hG _ (livePair L N k) ih.1 ih.2 q ⟨s, pphysical_ne (hA k) _ q s hs⟩
    · rintro (Y | i) ne
      · exact ih.2 Y ne
      · exact ih.1 i.val ne

/-! ## Field locality -/

open Surrogate (FieldAgree bare_gap_fields)

theorem fieldAgree_restrict {o : ℤ} {h h' : Stream} {l r R l' r' R' : ℕ}
    (agree : FieldAgree L o h h' l r R) (hl : l ≤ l') (hr : r' ≤ r) (hR : R' ≤ R) :
    FieldAgree L o h h' l' r' R' := fun j hj hj' => agree j (by omega) (by omega)

theorem pshell_eq_of_dc {F : CFamily L} (η A : ℝ) (hi : ℕ) (X X' : CState F N)
    (q : (shells F hi).Label) (t : Config L) (hn : X.rows q.1.val t = X'.rows q.1.val t)
    (hd : ∀ c l r, dc X.con (F.flip q.1.val) t c l r = dc X'.con (F.flip q.1.val) t c l r) :
    pcappedShell η A F hi X q t = pcappedShell η A F hi X' q t := by
  have hw (l r : ℕ) : dw X.con (F.flip q.1.val) t l r = dw X'.con (F.flip q.1.val) t l r := by
    simp only [dw_eq,hd]
  obtain ⟨i,idx⟩ := q
  unfold pcappedShell
  rw [hn]
  congr 2
  rcases idx with _ | ⟨u,Y⟩ | ⟨v,Y⟩ | ⟨u,v,Y⟩ | ⟨u,v,Y,Z⟩ | ⟨u,v,Y,Z⟩ <;>
    simp only [coefWith,lch,rch,hd,hw]

/-- **Field locality of the surrogate with a profile**: a row (atom) of `psnap … k` reads
the longitudinal fields only on its interval padded by three sites per unit of degree. -/
theorem pfield_locality {η A : ℕ → ℝ} (hA : ∀ j, 0 < A j) (γ : ℝ) (o : ℤ) (L N : ℕ)
    (h h' : Stream) (aux : Stream × Stream) (k : ℕ) :
    let F := cfamily L N k
    let X := psnap η A γ (h,aux) o L N k
    let X' := psnap η A γ (h',aux) o L N k
    (∀ i, FieldAgree L o h h' (F.left i) (F.right i) (3*F.degree i) → X.rows i = X'.rows i) ∧
    (∀ Y, FieldAgree L o h h' (F.atomLeft Y) (F.atomRight Y) (3*F.atoms.degree Y) →
      X.atomRows Y = X'.atomRows Y) := by
  induction k with
  | zero => exact ⟨fun _ _ => rfl, fun Y => Empty.elim Y⟩
  | succ k ih =>
    let F := cfamily L N k
    let X := psnap η A γ (h,aux) o L N k
    let X' := psnap η A γ (h',aux) o L N k
    let hi := cut (k+1)
    let G := shells F hi
    have g1 := psnap_good hA γ (h,aux) o L N k (η := η)
    have g2 := psnap_good hA γ (h',aux) o L N k (η := η)
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨j,c⟩) agree
      · exact ih.1 i.val agree
      · let l := keyLeft F G (shellLeft F hi) (j.val+1) c
        let r := keyRight F G (shellRight F hi) (j.val+1) c
        let D := F.degree c.val.1 + (c.val.2.map G.degree).sum
        change FieldAgree L o h h' l r (3*D) at agree
        have seed : X.rows c.val.1 = X'.rows c.val.1 := ih.1 _ (fieldAgree_restrict agree
          (min'_le _ _ (mem_insert_self _ _)) (le_max' _ _ (mem_insert_self _ _))
          (by change 3*F.degree c.val.1 ≤ 3*D; dsimp [D]; omega))
        have cols (q : G.Label) (hq : q ∈ c.val.2) :
            pcappedShell (η k) (A k) F hi X q = pcappedShell (η k) (A k) F hi X' q := by
          have w := window_in (r₀ := F.right q.1.val) q.2 le_rfl
          have lo : l ≤ F.left q.1.val := (show l ≤ shellLeft F hi q from
            min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _
              (Multiset.mem_toFinset.mpr hq)))).trans w.1
          have up : F.right q.1.val ≤ r := w.2.trans (show shellRight F hi q ≤ r from
            le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (Multiset.mem_toFinset.mpr hq))))
          have deg : F.degree q.1.val ≤ (c.val.2.map G.degree).sum :=
            (Nat.le_add_right _ _).trans
              (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem G.degree hq))
          have pr := ih.1 q.1.val (fieldAgree_restrict agree lo up
            (by change 3*F.degree q.1.val ≤ 3*D; dsimp [D]; omega))
          have mask (m : Fin L) (hm : m ∈ maskSites (F.flip q.1.val)) :
              l ≤ m.val ∧ m.val ≤ r := by
            have incl := (sub_pad _ 1).trans (g1.buffer q.1.val)
            exact ⟨lo.trans (mem_seg.mp (incl hm)).1, (mem_seg.mp (incl hm)).2.trans up⟩
          funext t
          refine pshell_eq_of_dc (η k) (A k) hi X X' q t (congrFun pr t) ?_
          rintro (_ | Y) a b
          · change gap X.bare _ _ = gap X'.bare _ _
            rw [show X.bare = _ from g1.bare, show X'.bare = _ from g2.bare]
            exact bare_gap_fields o h h' aux _ _ fun m hm =>
              agree m (by have := (mask m hm).1; omega) (by have := (mask m hm).2; omega)
          · by_cases live : LiveAtom L N k Y
            · by_cases meet : ∃ m ∈ maskSites (F.flip q.1.val),
                    m ∈ (seg (F.atomLeft Y) (F.atomRight Y) : BoundedMBL.Multiscale.Region L)
              · obtain ⟨m,hm,hm'⟩ := meet
                have ⟨ml,mr⟩ := mem_seg.mp hm'
                have ⟨kl,kr⟩ := mask m hm
                have span : F.atomRight Y + 1 ≤ F.atomLeft Y + 3*F.atoms.degree Y :=
                  liveAtom_span L N k Y live
                have small : F.atoms.degree Y < cut k := atom_degree_lt L N k Y
                have seedD : cut k ≤ F.degree c.val.1 := clower L N k _
                have prD : cut k ≤ F.degree q.1.val := clower L N k _
                have eq := ih.2 Y (show FieldAgree L o h h' (F.atomLeft Y) (F.atomRight Y)
                    (3*F.atoms.degree Y) from fun n hn hn' => agree n (by dsimp [D]; omega)
                      (by dsimp [D]; omega))
                change gap (X.atomRows Y) _ _ = gap (X'.atomRows Y) _ _
                rw [show X.atomRows Y = X'.atomRows Y from eq]
              · have dis : Disjoint (seg (F.atomLeft Y) (F.atomRight Y))
                    (maskSites (F.flip q.1.val)) :=
                  disjoint_left.mpr (fun m hm hm' => meet ⟨m,hm',hm⟩)
                exact (gap_zero (g1.atomReads Y) dis _).trans
                  (gap_zero (g2.atomReads Y) dis _).symm
            · have zero (v : Stream) (s : Config L) :
                  (psnap η A γ (v,aux) o L N k).atomRows Y s = 0 := by
                by_contra ne
                exact live ((psnap_live hA γ (v,aux) o L N k).2 Y ⟨s,ne⟩)
              change gap (X.atomRows Y) _ _ = gap (X'.atomRows Y) _ _
              simp only [gap,X,X',zero]
        funext s
        change layerRows G F.toFamily _ (fun i t => weight _ (j.val+1) * X.rows i t) _ c s =
          layerRows G F.toFamily _ (fun i t => weight _ (j.val+1) * X'.rows i t) _ c s
        simp_rw [layerRows_eq_ordered]
        apply sum_congr rfl
        intro w hw
        have eq : ((unpack _ w).2 : Multiset G.Label) = c.val.2 :=
          congrArg Prod.snd (mem_filter.mp hw).2
        rw [seed]
        congr 2
        apply List.map_congr_left
        intro q hq
        rw [cols q (eq ▸ Multiset.mem_coe.mpr hq)]
    · rintro (Y | i) agree
      · exact ih.2 Y agree
      · exact ih.1 i.val agree

/-! ## Witness -/

/-- The structural hypotheses of this file (positive bases and caps, `6·A j ≤ θ`,
`|γ| ≤ θ`, monotone caps) are met by constant profiles `ε^κ`, `ε^α` (`ε > 0`), which by
`psnap_const`, `ppassing_const` reproduce the old run and tests. -/
theorem const_profile_witness {ε : ℝ} (he : 0 < ε) (κ α : ℝ) :
    (∀ j : ℕ, 0 < (fun _ => ε ^ κ : ℕ → ℝ) j) ∧ (∀ j : ℕ, 0 < (fun _ => ε ^ α : ℕ → ℝ) j) ∧
      Monotone (fun _ => ε ^ α : ℕ → ℝ) :=
  ⟨fun _ => Real.rpow_pos_of_pos he _, fun _ => Real.rpow_pos_of_pos he _,
    fun _ _ _ => le_rfl⟩

end ImbrieModel.GraphRotation.ConnectorGraded.Prof
