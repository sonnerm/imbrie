import imbrie.QPBXWO2
import imbrie.QPBXKer
import imbrie.QPBXDivDiff
import imbrie.QPM1Flat
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPBXRec
import imbrie.QPBXTermsTag
import imbrie.QLWin

/-! # QPBXW3 · package W3 (WEIGHT-K): `QPBXW2.ShellRowStmt`

The kernel of the shell `(i, t)` is a product of connector increments (`eI/bI/cI/dI`, bounded by
`Δ_abs`, `eI_abs`, ...) and one divided difference of `f_δ` at the gaps of the windows `depths t`.
The rows of the shell are those gaps (`hGapRow`, `lab (dset u p I) I p = splice W u p` on the
contiguous window), and the divided-difference bounds (`DivDiffFacts`) at the rows left by
`mtrans` give the claim. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW QPBXW QPT2Cat QPBXT

namespace QPBXW3

open QLWin

/-! ## Contiguity of windows -/

theorem cellOf_mono {L : ℕ} (Pt : Partition L) {a b : Fin L} (h : a ≤ b) :
    Pt.cellOf a ≤ Pt.cellOf b := by
  by_contra hc
  rw [not_le] at hc
  have := Pt.cell_lt hc (Pt.mem_cellOf b) (Pt.mem_cellOf a)
  exact absurd h (not_le.2 this)

/-- `winS` is a contiguous interval of sites. -/
theorem winS_contig {L : ℕ} (Pt : Partition L) (B : Finset (Fin Pt.n)) (l r : ℕ)
    {a b s : Fin L} (ha : a ∈ winS Pt B l r) (hb : b ∈ winS Pt B l r) (h1 : a ≤ s) (h2 : s ≤ b) :
    s ∈ winS Pt B l r := by
  rw [mem_winS] at ha hb ⊢
  have e1 := cellOf_mono Pt h1
  have e2 := cellOf_mono Pt h2
  rw [Fin.le_def] at e1 e2
  omega

theorem lo_le_hi {n : ℕ} (B : Finset (Fin n)) : lo B ≤ hi B := by
  unfold lo hi
  split_ifs with h
  · exact B.min'_le_max' h |> fun x => by exact_mod_cast x
  · exact le_rfl

theorem lo_lt {n : ℕ} (B : Finset (Fin n)) (hn : 0 < n) : lo B < n := by
  unfold lo
  split_ifs with h
  · exact (B.min' h).isLt
  · exact hn

/-- `winS` is nonempty as soon as there is a site. -/
theorem winS_nonempty {L : ℕ} (Pt : Partition L) (B : Finset (Fin Pt.n)) (l r : ℕ) (s0 : Fin L) :
    (winS Pt B l r).Nonempty := by
  have hn : 0 < Pt.n := (Pt.cellOf s0).pos
  let c : Fin Pt.n := ⟨lo B, lo_lt B hn⟩
  obtain ⟨s, hs⟩ := Pt.cell_nonempty c
  refine ⟨s, ?_⟩
  rw [mem_winS, Pt.cellOf_eq hs]
  have := lo_le_hi B
  show lo B ≤ lo B + l ∧ lo B ≤ hi B + r
  omega

theorem mem_dset {L : ℕ} (u p : Config L) (I : PP.Iv) (x : ℤ) :
    x ∈ dset u p I ↔ (∃ s : Fin L, u s ≠ p s ∧ ((s : ℕ) : ℤ) = x) ∧ I.lo ≤ x ∧ x ≤ I.hi := by
  simp only [dset, ne_eq, Finset.pure_def, Finset.bind_def, Finset.sup_singleton_apply,
    Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_and_eq_and]

/-- **The row label is the splice**: on the hull `I` of a contiguous nonempty window `W`,
`lab (dset u p I) I p = splice W u p`. -/
theorem lab_dset {L : ℕ} (W : Finset (Fin L)) (hne : W.Nonempty)
    (hc : ∀ a ∈ W, ∀ b ∈ W, ∀ s : Fin L, a ≤ s → s ≤ b → s ∈ W) (u p : Config L) :
    lab (dset u p (QPBXT.ivOf W)) (QPBXT.ivOf W) p = MBL.splice W u p := by
  have hI : ∀ s : Fin L, ((QPBXT.ivOf W).lo ≤ ((s : ℕ) : ℤ) ∧ ((s : ℕ) : ℤ) ≤ (QPBXT.ivOf W).hi) ↔
      s ∈ W := by
    intro s
    unfold QPBXT.ivOf
    simp only [hne, ↓reduceDIte]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : (W.min' hne) ≤ s := by
        rw [Fin.le_def]; exact_mod_cast h1
      have h2' : s ≤ W.max' hne := by
        rw [Fin.le_def]; exact_mod_cast h2
      exact hc _ (W.min'_mem hne) _ (W.max'_mem hne) s h1' h2'
    · intro hs
      have h1 := W.min'_le s hs
      have h2 := W.le_max' s hs
      rw [Fin.le_def] at h1 h2
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have f2 : ∀ a b : Fin 2, a ≠ b → 1 - b = a := by decide
  funext s
  unfold lab MBL.splice
  split_ifs with h1 h2 h2
  · have h3 := (mem_dset _ _ _ _).1 h1.2.2
    obtain ⟨⟨s', hs', hss'⟩, -⟩ := h3
    have : s' = s := Fin.ext (by exact_mod_cast hss')
    subst this
    exact f2 _ _ hs'
  · exact absurd ((hI s).1 ⟨h1.1, h1.2.1⟩) h2
  · by_contra hne
    exact h1 ⟨(hI s).2 h2 |> fun h => ((hI s).2 h2).1, ((hI s).2 h2).2,
      (mem_dset _ _ _ _).2 ⟨⟨s, fun e => hne e.symm, rfl⟩, (hI s).2 h2⟩⟩
  · rfl

/-! ## The scalar bounds at the transferred rows -/

section Scalar

open ImbrieModel.RecordStage (first second)

/-- The product of `rowF` over a list of rows. -/
def rowP (δ : ℝ) (val : KRow → ℝ) (l : List KRow) : ℝ := (l.map fun h => rowF δ (val h)).prod

theorem rowF_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 < rowF δ x :=
  inv_pos.2 (lt_max_of_lt_right hδ)

theorem rowF_anti {δ : ℝ} (hδ : 0 < δ) {x y : ℝ} (h : |x| ≤ |y|) : rowF δ y ≤ rowF δ x := by
  unfold rowF
  exact inv_anti₀ (lt_max_of_lt_right hδ) (max_le_max h le_rfl)

variable (c : Birth.Stage.Cutoff)

theorem fW_zero_nhds {δ : ℝ} (hδ : 0 < δ) : fW c δ =ᶠ[nhds 0] fun _ => 0 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx
  have : |x| ≤ δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    exact hx.le
  exact (QPBXDivDiff.divDiffFacts c).zero δ x hδ this

theorem first_00 {δ : ℝ} (hδ : 0 < δ) : first (fW c δ) 0 0 = 0 := by
  simp only [first, ite_true]
  rw [(fW_zero_nhds c hδ).deriv_eq]
  simp

theorem second_000 {δ : ℝ} (hδ : 0 < δ) : second (fW c δ) 0 0 0 = 0 := by
  simp only [second, ite_true]
  have h1 : deriv (fW c δ) =ᶠ[nhds 0] fun _ => 0 := by
    have := (fW_zero_nhds c hδ).eventuallyEq_nhds
    filter_upwards [this] with y hy
    rw [hy.deriv_eq]
    simp
  rw [h1.deriv_eq]
  simp

theorem sec0 {δ : ℝ} (hδ : 0 < δ) (Kz : ℝ) (hK : ∀ y z : ℝ,
    |second (fW c δ) 0 y z| ≤ Kz * rowF δ y * rowF δ z * (rowF δ y + rowF δ z)) (y z : ℝ) :
    |second (fW c δ) 0 y z| ≤
      2 * |Kz| * (rowF δ y * rowF δ z * rowF δ (if |y| ≤ |z| then y else z)) := by
  refine (hK y z).trans ?_
  have hy := rowF_pos hδ y
  have hz := rowF_pos hδ z
  have hsum : rowF δ y + rowF δ z ≤ 2 * rowF δ (if |y| ≤ |z| then y else z) := by
    split_ifs with h
    · have := rowF_anti hδ h
      linarith
    · have := rowF_anti hδ (le_of_lt (not_le.1 h))
      linarith
  have h1 : Kz * rowF δ y * rowF δ z * (rowF δ y + rowF δ z) ≤
      |Kz| * rowF δ y * rowF δ z * (rowF δ y + rowF δ z) := by
    have hkz := le_abs_self Kz
    have h2 : 0 ≤ rowF δ y * rowF δ z * (rowF δ y + rowF δ z) := by positivity
    calc Kz * rowF δ y * rowF δ z * (rowF δ y + rowF δ z)
        = Kz * (rowF δ y * rowF δ z * (rowF δ y + rowF δ z)) := by ring
      _ ≤ |Kz| * (rowF δ y * rowF δ z * (rowF δ y + rowF δ z)) :=
        mul_le_mul_of_nonneg_right hkz h2
      _ = |Kz| * rowF δ y * rowF δ z * (rowF δ y + rowF δ z) := by ring
  have h3 : |Kz| * rowF δ y * rowF δ z * (rowF δ y + rowF δ z) ≤
      |Kz| * rowF δ y * rowF δ z * (2 * rowF δ (if |y| ≤ |z| then y else z)) := by
    apply mul_le_mul_of_nonneg_left hsum
    positivity
  exact (h1.trans h3).trans_eq (by ring)

theorem le_K {x p k K : ℝ} (h : |x| ≤ k * p) (hp : 0 ≤ p) (hk : k ≤ K) : |x| ≤ K * p :=
  h.trans (mul_le_mul_of_nonneg_right hk hp)

/-- The scalar bounds at the rows left by `mtrans`, with one constant. -/
def DDb (K : ℝ) : Prop := 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∀ val : KRow → ℝ,
    (∀ a, |fW c δ (val a)| ≤ K * rowP δ val (mtrans val [a])) ∧
    (∀ a b, |first (fW c δ) (val a) (val b)| ≤ K * rowP δ val (mtrans val [a, b])) ∧
    (∀ a b d, |second (fW c δ) (val a) (val b) (val d)| ≤
      K * rowP δ val (mtrans val [a, b, d]))

theorem dd_const : ∃ K : ℝ, DDb c K := by
  have D := QPBXDivDiff.divDiffFacts c
  obtain ⟨Kf, hKf⟩ := D.f_le
  obtain ⟨K1, hK1⟩ := D.first_le
  obtain ⟨K0, hK0⟩ := D.first_zero
  obtain ⟨K2, hK2⟩ := D.second_le
  obtain ⟨Kz, hKz⟩ := D.second_zero
  obtain ⟨Kw, hKw⟩ := D.second_zero2
  have a1 := abs_nonneg Kf
  have a2 := abs_nonneg K1
  have a3 := abs_nonneg K0
  have a4 := abs_nonneg K2
  have a5 := abs_nonneg Kz
  have a6 := abs_nonneg Kw
  refine ⟨2 * (|Kf| + |K1| + |K0| + |K2| + |Kz| + |Kw|), by positivity, ?_⟩
  intro δ hδ val
  have hp : ∀ x, 0 < rowF δ x := rowF_pos hδ
  set K : ℝ := 2 * (|Kf| + |K1| + |K0| + |K2| + |Kz| + |Kw|) with hKdef
  have kf : Kf ≤ K := (le_abs_self _).trans (by rw [hKdef]; linarith)
  have k1 : K1 ≤ K := (le_abs_self _).trans (by rw [hKdef]; linarith)
  have k0 : K0 ≤ K := (le_abs_self _).trans (by rw [hKdef]; linarith)
  have k2 : K2 ≤ K := (le_abs_self _).trans (by rw [hKdef]; linarith)
  have kz : 2 * |Kz| ≤ K := by rw [hKdef]; linarith
  have kw : Kw ≤ K := (le_abs_self _).trans (by rw [hKdef]; linarith)
  have K0nn : 0 ≤ K := by rw [hKdef]; positivity
  have firstz : ∀ y : ℝ, |first (fW c δ) 0 y| ≤ K * (rowF δ y * rowF δ y * 1) := by
    intro y
    have h := hK0 δ y hδ
    rw [sq] at h
    exact le_K (p := rowF δ y * rowF δ y * 1) (by rw [mul_one]; exact h)
      (by have := hp y; positivity) k0
  have secz : ∀ y z : ℝ, |second (fW c δ) 0 y z| ≤
      K * (rowF δ y * rowF δ z * rowF δ (if |y| ≤ |z| then y else z)) := by
    intro y z
    have h := sec0 c hδ Kz (fun y z => hKz δ y z hδ) y z
    refine le_K (p := rowF δ y * rowF δ z * rowF δ (if |y| ≤ |z| then y else z)) ?_
      (by have := hp y; have := hp z; have := hp (if |y| ≤ |z| then y else z); positivity) kz
    exact h
  have secz2 : ∀ z : ℝ, |second (fW c δ) 0 0 z| ≤ K * (rowF δ z * rowF δ z * rowF δ z) := by
    intro z
    have h := hKw δ z hδ
    refine le_K (p := rowF δ z * rowF δ z * rowF δ z) ?_ (by have := hp z; positivity) kw
    calc _ ≤ _ := h
      _ = _ := by ring
  have sy : ∀ x y z : ℝ, second (fW c δ) x y z = second (fW c δ) y x z ∧
      second (fW c δ) x y z = second (fW c δ) x z y := fun x y z => D.second_symm δ x y z hδ
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp only [mtrans, rowP]
    split_ifs with h
    · rw [h]
      simp only [List.map_nil, List.prod_nil, mul_one, D.zero δ 0 hδ (by simpa using hδ.le)]
      simpa using K0nn
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact le_K (hKf δ _ hδ) (hp _).le kf
  · intro a b
    simp only [mtrans, rowP]
    split_ifs with ha hb hb
    · rw [ha, hb, first_00 c hδ]
      simpa using K0nn
    · rw [ha]
      simpa using firstz (val b)
    · rw [ImbrieModel.RecordStage.first_symm, hb]
      simpa using firstz (val a)
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have := hK1 δ (val a) (val b) hδ
      have h1 := hp (val a)
      have h2 := hp (val b)
      refine le_K (p := rowF δ (val a) * rowF δ (val b)) (by linarith [this]) (by positivity) k1
  · intro a b d
    simp only [mtrans, rowP]
    have ite_val : ∀ (a b : KRow) (y z : ℝ), val a = y → val b = z →
        val (if |y| ≤ |z| then a else b) = if |y| ≤ |z| then y else z := by
      intro a b y z h1 h2
      split_ifs <;> simp [*]
    have fin3 : ∀ (y z : ℝ) (a b : KRow), val a = y → val b = z →
        |second (fW c δ) 0 y z| ≤
          K * (rowF δ y * (rowF δ z * rowF δ (val (if |y| ≤ |z| then a else b)))) := by
      intro y z a b h1 h2
      rw [ite_val a b y z h1 h2]
      refine (secz y z).trans (le_of_eq ?_)
      ring
    by_cases ha : val a = 0
    · by_cases hb : val b = 0
      · by_cases hd : val d = 0
        · simp [List.filter, ha, hb, hd, second_000 c hδ]
          exact K0nn
        · simp [List.filter, ha, hb, hd]
          refine (secz2 _).trans (le_of_eq ?_)
          ring
      · by_cases hd : val d = 0
        · simp [List.filter, ha, hb, hd]
          rw [(sy 0 (val b) 0).2]
          refine (secz2 _).trans (le_of_eq ?_)
          ring
        · simp [List.filter, ha, hb, hd]
          have := fin3 (val b) (val d) b d rfl rfl
          simpa using this
    · by_cases hb : val b = 0
      · by_cases hd : val d = 0
        · simp [List.filter, ha, hb, hd]
          rw [(sy (val a) 0 0).1, (sy 0 (val a) 0).2]
          refine (secz2 _).trans (le_of_eq ?_)
          ring
        · simp [List.filter, ha, hb, hd]
          rw [(sy (val a) 0 (val d)).1]
          have := fin3 (val a) (val d) a d rfl rfl
          simpa using this
      · by_cases hd : val d = 0
        · simp [List.filter, ha, hb, hd]
          rw [(sy (val a) (val b) 0).2, (sy (val a) 0 (val b)).1]
          have := fin3 (val a) (val b) a b rfl rfl
          simpa using this
        · simp [List.filter, ha, hb, hd]
          have := hK2 δ (val a) (val b) (val d) hδ
          refine le_K (p := rowF δ (val a) * (rowF δ (val b) * rowF δ (val d))) ?_
            (by have := hp (val a); have := hp (val b); have := hp (val d); positivity) k2
          calc _ ≤ _ := this
            _ = _ := by ring

end Scalar

/-! ## The shell kernel -/

theorem lab_dset_win {L : ℕ} (Pt : Partition L) (B : Finset (Fin Pt.n)) (l r : ℕ)
    (u p : Config L) :
    lab (dset u p (QPBXT.ivOf (winS Pt B l r))) (QPBXT.ivOf (winS Pt B l r)) p =
      MBL.splice (winS Pt B l r) u p := by
  by_cases hL : IsEmpty (Fin L)
  · funext s
    exact (hL.false s).elim
  · rw [not_isEmpty_iff] at hL
    obtain ⟨s0⟩ := hL
    exact lab_dset _ (winS_nonempty Pt B l r s0)
      (fun a ha b hb s h1 h2 => winS_contig Pt B l r ha hb h1 h2) u p

theorem atom_val_le {L : ℕ} (X : State L) (B : Finset (Fin X.part.n)) (j : X.aIdx)
    (c : PV.Cfg X.part.n (Config L)) : |((X.pvFrame B).atom j).val c| ≤ ‖(X.atom j).op‖ := by
  show |((X.atom j).op (Transfer.dec X.part (PV.splice (X.atom j).book c fun _ => 0))
    (Transfer.dec X.part (PV.splice (X.atom j).book c fun _ => 0))).re| ≤ _
  exact (Complex.abs_re_le_norm _).trans (QPM1.norm_entry_le _ _ _)

theorem rowP_nonneg {δ : ℝ} (hδ : 0 < δ) (val : KRow → ℝ) (l : List KRow) :
    0 ≤ rowP δ val l :=
  List.prod_nonneg (by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨h, -, rfl⟩ := hx
    exact (rowF_pos hδ _).le)

theorem comb1 {x y m k P c : ℝ} (hx : |x| ≤ c * m) (hy : |y| ≤ k * P) :
    |x * y| ≤ c * m * (k * P) := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx)

theorem fin1 {c m K P : ℝ} (hc : c ≤ 16) (hm : 0 ≤ m) (hK : 0 ≤ K) (hP : 0 ≤ P) :
    c * m * (K * P) ≤ 16 * K * m * P := by
  have h : 0 ≤ K * m * P := by positivity
  calc c * m * (K * P) = c * (K * m * P) := by ring
    _ ≤ 16 * (K * m * P) := mul_le_mul_of_nonneg_right hc h
    _ = 16 * K * m * P := by ring

theorem fin2 {m1 m2 K P : ℝ} (_hm1 : 0 ≤ m1) (_hm2 : 0 ≤ m2) (_hK : 0 ≤ K) (_hP : 0 ≤ P) :
    4 * m1 * (4 * m2) * (K * P) ≤ 16 * K * (m1 * m2) * P :=
  le_of_eq (by ring)

theorem comb2 {x1 x2 y m1 m2 k P c : ℝ} (hx1 : |x1| ≤ c * m1) (hx2 : |x2| ≤ c * m2)
    (hy : |y| ≤ k * P) :
    |x1 * x2 * y| ≤ c * m1 * (c * m2) * (k * P) := by
  rw [abs_mul, abs_mul]
  have h1 : 0 ≤ c * m1 := (abs_nonneg x1).trans hx1
  have h2 : 0 ≤ c * m2 := (abs_nonneg x2).trans hx2
  exact mul_le_mul (mul_le_mul hx1 hx2 (abs_nonneg _) h1) hy (abs_nonneg _) (mul_nonneg h1 h2)

theorem core {L : ℕ} (P : Params) (Y : GState L) (j : ℕ) (i : Y.st.ord.idx) (K : ℝ) (hK : DDb P.χ K)
    (plusAt : ℕ → Config L) (hplus : plusAt j = Y.st.plus) (val : KRow → ℝ)
    (hval : ∀ (l r : ℕ) (u v : Config L),
      val ⟨j, QPBXT.ivOf (winS Y.st.part (Y.st.ord.entry i).book l r),
        dset u Y.st.plus (QPBXT.ivOf (winS Y.st.part (Y.st.ord.entry i).book l r)),
        dset v Y.st.plus (QPBXT.ivOf (winS Y.st.part (Y.st.ord.entry i).book l r))⟩ =
      (Weak.frame Y.st i).gap l r (Transfer.enc Y.st.part u) (Transfer.enc Y.st.part v))
    (hwin : 0 < Weak.win P Y.st i) (t : ShellIx Y.st.aIdx) (u v : Config L) :
    |QPBXM.shKer P Y.st i t u v| ≤
      16 * K * (t.conns.map fun a => ‖(Y.st.atom a).op‖).prod *
        ((mtrans val (krows (sinfo P j Y i t) plusAt u v)).map
          fun h => rowF (Weak.win P Y.st i) (val h)).prod := by
  have hM := atom_val_le Y.st (Y.st.ord.entry i).book
  obtain ⟨hK0, hKd⟩ := hK
  obtain ⟨Hf, H1, H2⟩ := hKd _ hwin val
  unfold QPBXM.shKer
  have hv : ∀ l r, (Weak.frame Y.st i).gap l r (Transfer.enc Y.st.part u)
      (Transfer.enc Y.st.part v) = val ⟨j, QPBXT.ivOf (winS Y.st.part (Y.st.ord.entry i).book l r),
        dset u Y.st.plus (QPBXT.ivOf (winS Y.st.part (Y.st.ord.entry i).book l r)),
        dset v Y.st.plus (QPBXT.ivOf (winS Y.st.part (Y.st.ord.entry i).book l r))⟩ :=
    fun l r => (hval l r u v).symm
  have hM' : ∀ (j : Y.st.aIdx) (c : PV.Cfg Y.st.part.n (Config L)),
      |((Weak.frame Y.st i).atom j).val c| ≤ ‖(Y.st.atom j).op‖ := hM
  cases t with
  | base =>
    simp only [QLShell.ker, krows, sinfo, depths, List.map_cons, List.map_nil, hplus, hv,
      ShellIx.conns, List.prod_nil, mul_one]
    refine le_trans (Hf _) ?_
    have key : ∀ P : ℝ, 0 ≤ P → K * P ≤ 16 * K * P := fun P hP => by linarith [mul_nonneg hK0 hP]
    exact key _ (rowP_nonneg hwin val _)
  | oneL l j' =>
    simp only [QLShell.ker, krows, sinfo, depths, List.map_cons, List.map_nil, hplus, hv,
      ShellIx.conns, List.prod_nil, List.prod_cons, mul_one]
    have he := (Weak.frame Y.st i).eI_abs (M := fun j => ‖(Y.st.atom j).op‖) hM' j' l 0
      (Transfer.enc Y.st.part u) (Transfer.enc Y.st.part v)
    exact (comb1 he (H1 _ _)).trans (fin1 (by norm_num) (norm_nonneg _) hK0
      (rowP_nonneg hwin val _))
  | oneR r j' =>
    simp only [QLShell.ker, krows, sinfo, depths, List.map_cons, List.map_nil, hplus, hv,
      ShellIx.conns, List.prod_nil, List.prod_cons, mul_one]
    have he := (Weak.frame Y.st i).bI_abs (M := fun j => ‖(Y.st.atom j).op‖) hM' j' 0 r
      (Transfer.enc Y.st.part u) (Transfer.enc Y.st.part v)
    exact (comb1 he (H1 _ _)).trans (fin1 (by norm_num) (norm_nonneg _) hK0
      (rowP_nonneg hwin val _))
  | mixD l r j' =>
    simp only [QLShell.ker, krows, sinfo, depths, List.map_cons, List.map_nil, hplus, hv,
      ShellIx.conns, List.prod_nil, List.prod_cons, mul_one]
    have he := (Weak.frame Y.st i).dI_abs (M := fun j => ‖(Y.st.atom j).op‖) hM' j' l r
      (Transfer.enc Y.st.part u) (Transfer.enc Y.st.part v)
    exact (comb1 he (H1 _ _)).trans (fin1 (by norm_num) (norm_nonneg _) hK0
      (rowP_nonneg hwin val _))
  | mixBC l r j' k =>
    simp only [QLShell.ker, krows, sinfo, depths, List.map_cons, List.map_nil, hplus, hv,
      ShellIx.conns, List.prod_nil, List.prod_cons, mul_one]
    have hb := (Weak.frame Y.st i).bI_abs (M := fun j => ‖(Y.st.atom j).op‖) hM' j' l r
      (Transfer.enc Y.st.part u) (Transfer.enc Y.st.part v)
    have hc := (Weak.frame Y.st i).eI_abs (M := fun j => ‖(Y.st.atom j).op‖) hM' k l (r + 1)
      (Transfer.enc Y.st.part u) (Transfer.enc Y.st.part v)
    exact (comb2 hb hc (H2 _ _ _)).trans (fin2 (norm_nonneg _) (norm_nonneg _) hK0
      (rowP_nonneg hwin val _))
  | mixBE l r j' k =>
    simp only [QLShell.ker, krows, sinfo, depths, List.map_cons, List.map_nil, hplus, hv,
      ShellIx.conns, List.prod_nil, List.prod_cons, mul_one]
    have hb := (Weak.frame Y.st i).bI_abs (M := fun j => ‖(Y.st.atom j).op‖) hM' j' l r
      (Transfer.enc Y.st.part u) (Transfer.enc Y.st.part v)
    have hc := (Weak.frame Y.st i).eI_abs (M := fun j => ‖(Y.st.atom j).op‖) hM' k l r
      (Transfer.enc Y.st.part u) (Transfer.enc Y.st.part v)
    exact (comb2 hb hc (H2 _ _ _)).trans (fin2 (norm_nonneg _) (norm_nonneg _) hK0
      (rowP_nonneg hwin val _))

/-- **WEIGHT-K** (`QPBXW2.ShellRowStmt`). -/
theorem hShellRow : QPBXW2.ShellRowStmt := by
  intro F γ
  obtain ⟨Kd, hKd⟩ := dd_const (F.P γ).χ
  refine ⟨16 * Kd, by have := hKd.1; positivity, ?_⟩
  intro L ω j i t u v hsupp hwin
  have hrow : ∀ (l r : ℕ) (u v : Config L), QPT2RL.actRow F γ L ω
      ⟨j, QPBXT.ivOf (winS (F.runAt γ ω L j).1.st.part (((F.runAt γ ω L j).1.st.ord.entry i).book) l r),
        dset u (F.runAt γ ω L j).1.st.plus (QPBXT.ivOf (winS (F.runAt γ ω L j).1.st.part
          ((F.runAt γ ω L j).1.st.ord.entry i).book l r)),
        dset v (F.runAt γ ω L j).1.st.plus (QPBXT.ivOf (winS (F.runAt γ ω L j).1.st.part
          ((F.runAt γ ω L j).1.st.ord.entry i).book l r))⟩ =
      (Weak.frame (F.runAt γ ω L j).1.st i).gap l r
        (Transfer.enc (F.runAt γ ω L j).1.st.part u)
        (Transfer.enc (F.runAt γ ω L j).1.st.part v) := by
    intro l r u v
    have := QPBXKer.hGapRow L (F.runAt γ ω L j).1.st ((F.runAt γ ω L j).1.st.ord.entry i).book
      hsupp l r u v
    unfold QPT2RL.actRow
    simp only
    rw [lab_dset_win, lab_dset_win]
    exact this.symm
  exact core (F.Pr γ ω) (F.runAt γ ω L j).1 j i Kd hKd (plusRun F γ ω L) rfl
    (QPT2RL.actRow F γ L ω) hrow hwin t u v

end QPBXW3
