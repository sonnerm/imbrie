import imbrie.QRL6
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCert
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPClsWinChk

/-! # QRL6B · L6b `MovedLenR`: conditional on the component-diameter statement H1 (`CompDiamStmt`)

Round of 2026-12-09, M9 L6, piece L6b. New file; no existing file edited.

**Delivered (stuck exit).** `l6b_of_H1 : CompDiamStmt (F3q Crec P) γ (cutQ Crec P γ) KA → L6bStmt Crec P γ KA p'`,
proved: not thin (`hullLen ≥ g/12`, `δ = 1/12`), not short (`T₀ = max 1 (192 K_A)`, so `192 K_A m < g`, using
`p' > 1` and `m ≥ 1` or `m = 0`), and the diameter statement `|y − e| ≤ 4 K_A M_U` give `4|y − e| ≤ 16 K_A M_U
< g/12 ≤ hullLen`.

**Obstruction (H1).** `CompDiamStmt` (the paper's `d_U ≤ 4 K_A M_U`, CP2-B §8.2) is NOT in Lean and I could not
prove it from `GeoHyp`: (i) absorbed births have their guards inside the absorber's guard (`absorb`, mono tags),
so a component is a union of guards of LIVE cores (plus nothing new); (ii) live cores are separated only by
`sep (a P.k) < gap`, with `P.k ≤ P'.k`, i.e. by the SMALLER clock's `sep`; (iii) a chain of live cores of
increasing clocks `k₁ < k₂ < …` can have all gaps `≈ sep (a_{k_i})`, overlapping guards `K_A (m_i + m_{i+1})`
as soon as `K_A m_{i+1} ≳ sep (a_{k_i})`; (iv) the lemma needs a geometric-sum bound on `Σ K_A m_i` that uses
`a_{k+1} ≥ 1.7 a_k` AND `K_A ≤ sep/a` (not a hypothesis of `L6bStmt`: `K_A ≥ cQneed` is only a lower bound).
For same-clock cores (equal tags `m`) with `K_A m ≥ sep(a_k)/2` a chain of `N` live cores with gaps just above
`sep` has diameter `≈ N sep` against `4 K_A m`: it fails once `N sep > 4 K_A m`, and nothing in the record
bounds `N`. At `K_A ≤ 331000`, `sep ≥ 10^16 a` (QR_YC_log L3) same-clock guards cannot overlap at all.
`pure_chain_fails` below shows the pure combinatorial statement (no separation) is false.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPBXT QPBXTCStop

namespace QRL6B

open PX.FH QPBXTC.CLEx QPBXTCCert QPBXTCCls QPClsWin QRL6

/-! ## 1. The diameter statement -/

section Pure

/-- **H1 for a core list (pure)**: every site `y` of the component of a guarded site `e` lies within
`4 K_A M_U` of `e`, with `M_U` the largest tag of the component (stated as: some core `b'` of the component
of `e` has `|y − e| ≤ 4 K_A tg b'`; `M_U` is attained). -/
def PureCompDiam (cs : List BirthRec) (KA : ℝ) (tg : BirthRec → ℕ) : Prop :=
  ∀ e : ℤ, InG cs KA tg e → ∀ y ∈ QPBXTCCls.Reg cs KA tg e,
    ∃ b ∈ cs, ∃ b' ∈ cs, Gd KA tg b e ∧ Conn cs KA tg b b' ∧ (|((y : ℝ) - e)|) ≤ 4 * KA * (tg b' : ℝ)

/-- The pure statement holds for an empty core list (witness that it is not contradictory). -/
theorem pureCompDiam_nil (KA : ℝ) (tg : BirthRec → ℕ) : PureCompDiam [] KA tg := by
  intro e he
  obtain ⟨b, hb, -⟩ := he
  simp at hb

/-- The core with quantum interval `{2n}` (a point), guard interval equal to it, clock `0`. -/
def chainCore (n : ℤ) : BirthRec :=
  ⟨0, ⟨2 * n, 2 * n, le_rfl⟩, ⟨2 * n, 2 * n, le_rfl⟩, ⟨2 * n, 2 * n, le_rfl⟩⟩

/-- **Chain shape (pure, no separation)**: three equal-tag cores `K_A = 1`, tag `1`, quantum points
`0, 2, 4` (guards `[-1,1], [1,3], [3,5]` overlapping pairwise) form one component of diameter `6 > 4 K_A M_U = 4`.
So `PureCompDiam` needs a geometric hypothesis (live-core separation larger than `2 K_A` tags); it is not a
consequence of the guard definitions. -/
theorem pure_chain_fails :
    ¬ PureCompDiam [chainCore 0, chainCore 1, chainCore 2] 1 (fun _ => 1) := by
  intro h
  have g0 : ∀ n : ℤ, ∀ x : ℤ, 2 * n - 1 ≤ x → x ≤ 2 * n + 1 →
      Gd (1 : ℝ) (fun _ => 1) (chainCore n) x := by
    intro n x h1 h2
    refine ⟨?_, ?_⟩
    · simp only [chainCore, Nat.cast_one, mul_one]
      have : ((2 * n - 1 : ℤ) : ℝ) ≤ x := by exact_mod_cast h1
      push_cast at this ⊢; linarith
    · simp only [chainCore, Nat.cast_one, mul_one]
      have : (x : ℝ) ≤ ((2 * n + 1 : ℤ) : ℝ) := by exact_mod_cast h2
      push_cast at this ⊢; linarith
  have m0 : chainCore 0 ∈ [chainCore 0, chainCore 1, chainCore 2] := by simp
  have m1 : chainCore 1 ∈ [chainCore 0, chainCore 1, chainCore 2] := by simp
  have m2 : chainCore 2 ∈ [chainCore 0, chainCore 1, chainCore 2] := by simp
  have c01 : Conn [chainCore 0, chainCore 1, chainCore 2] 1 (fun _ => 1) (chainCore 0) (chainCore 1) :=
    conn_of_gd m0 m1 (x := 1) (g0 0 1 (by norm_num) (by norm_num)) (g0 1 1 (by norm_num) (by norm_num))
  have c12 : Conn [chainCore 0, chainCore 1, chainCore 2] 1 (fun _ => 1) (chainCore 1) (chainCore 2) :=
    conn_of_gd m1 m2 (x := 3) (g0 1 3 (by norm_num) (by norm_num)) (g0 2 3 (by norm_num) (by norm_num))
  have hG : InG [chainCore 0, chainCore 1, chainCore 2] 1 (fun _ => 1) (-1) :=
    ⟨chainCore 0, m0, g0 0 (-1) (by norm_num) (by norm_num)⟩
  have hy : (5 : ℤ) ∈ QPBXTCCls.Reg [chainCore 0, chainCore 1, chainCore 2] 1 (fun _ => 1) (-1) := by
    unfold QPBXTCCls.Reg
    simp only [hG, ↓reduceIte]
    exact ⟨chainCore 0, m0, chainCore 2, m2, g0 0 (-1) (by norm_num) (by norm_num),
      (Relation.EqvGen.trans _ _ _ c01 c12), g0 2 5 (by norm_num) (by norm_num)⟩
  obtain ⟨b, hb, b', hb', hGd, hC, hd⟩ := h (-1) hG 5 hy
  norm_num at hd

end Pure

section Stmt
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (KA : ℝ)

/-- **`CompDiamStmt` (H1, the exact diameter statement at `csW`; CP2-B §8.2)**: at every surviving term of a
capped shell, the pure statement `PureCompDiam` holds for the core list `csW` of the term with the radius
`K_A` and the tags `tgF`: every site of the component of a guarded site `e` lies within `4 K_A M_U` of `e`. -/
def CompDiamStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        PureCompDiam (csW F γ ω j i τ) KA (tgF F γ)

end Stmt

/-! ## 2. L6b from H1 -/

section Main
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem l6b_of_H1 {P : DisorderLaw} {γ : ℝ} {KA p' : ℝ}
    (hH : CompDiamStmt (F3q Crec P) γ (cutQ Crec P γ) KA) : L6bStmt Crec P γ KA p' := by
  intro hγ hK hp zs ps L ω j i t hf τ hτ hne x hx he s y hy
  have hK0 : 0 ≤ KA := le_trans (by rw [QUConst.cQneed_F3g]; norm_num) hK
  have hg := QPClsWin.gradePosR_F3g (Crec := Crec) P QUConst.qStar hγ (cutQ Crec P γ) L ω j i t hf τ hτ hne x hx
  obtain ⟨-, hn⟩ := effF_clsW_none hg he
  have hn' := hn
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn'
  obtain ⟨-, -, -, hthin, -, hshort⟩ := clsNW_none_iff.mp hn'
  have hrow := mem_rowsAt hx
  have hth := hthin x.2 hrow
  have hact : (act x.2).Nonempty := act_ne_of_not_thin hth
  have hth' : (1 / 12 : ℝ) * (x.1.grade : ℝ) ≤ ((hullLen x.2 : ℤ) : ℝ) := by
    unfold ThinRow at hth
    exact not_lt.mp (fun h => hth (Or.inr h))
  have hhl0 : (0 : ℝ) ≤ ((hullLen x.2 : ℤ) : ℝ) :=
    le_trans (by positivity) hth'
  suffices hmain : (4 : ℝ) * |((y : ℝ) - (endS x.2 s : ℤ))| ≤ ((hullLen x.2 : ℤ) : ℝ) by
    have h2 : ((4 * |y - endS x.2 s| : ℤ) : ℝ) ≤ ((hullLen x.2 : ℤ) : ℝ) := by
      push_cast
      exact hmain
    exact_mod_cast h2
  by_cases hG : InG (csW (F3q Crec P) γ ω j i τ) (prPaper KA p').KA (tgF (F3q Crec P) γ) (endS x.2 s)
  · obtain ⟨b, hb, b', hb', hGd, hC, hd⟩ := hH L ω j i t hf τ hτ hne _ hG y hy
    have hns := hshort x.2 hrow
    have hlt : ¬ ((x.1.grade : ℝ) ≤ (prPaper KA p').T0 * ((tgF (F3q Crec P) γ b' : ℕ) : ℝ) ^ (prPaper KA p').p') :=
      fun hle => hns ⟨hact, s, b, hb, b', hb', hGd, hC, hle⟩
    replace hlt := not_le.mp hlt
    have hmnat : (0 : ℝ) ≤ ((tgF (F3q Crec P) γ b' : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmcase : ((tgF (F3q Crec P) γ b' : ℕ) : ℝ) = 0 ∨ 1 ≤ ((tgF (F3q Crec P) γ b' : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (tgF (F3q Crec P) γ b') with h0 | h0
      · left; simp [h0]
      · right; exact_mod_cast h0
    have hd' : |((y : ℝ) - (endS x.2 s : ℤ))| ≤ 4 * KA * ((tgF (F3q Crec P) γ b' : ℕ) : ℝ) := hd
    simp only [prPaper] at hlt
    rcases hmcase with h0 | h1
    · rw [h0] at hd'
      have : |((y : ℝ) - (endS x.2 s : ℤ))| ≤ 0 := by simpa using hd'
      linarith
    · have h2 : (tgF (F3q Crec P) γ b' : ℝ) ≤ (tgF (F3q Crec P) γ b' : ℝ) ^ p' :=
        Real.self_le_rpow_of_one_le h1 hp.le
      have h3 : 192 * KA * ((tgF (F3q Crec P) γ b' : ℕ) : ℝ) ≤
          max 1 (192 * KA) * ((tgF (F3q Crec P) γ b' : ℕ) : ℝ) ^ p' := by
        calc 192 * KA * ((tgF (F3q Crec P) γ b' : ℕ) : ℝ)
            ≤ max 1 (192 * KA) * ((tgF (F3q Crec P) γ b' : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hmnat
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one (le_max_left _ _))
      nlinarith [abs_nonneg ((y : ℝ) - (endS x.2 s : ℤ))]
  · have : QPBXTCCls.Reg (csW (F3q Crec P) γ ω j i τ) (prPaper KA p').KA (tgF (F3q Crec P) γ) (endS x.2 s) =
        {endS x.2 s} := by
      unfold QPBXTCCls.Reg; simp only [hG, ↓reduceIte]
    rw [this, Set.mem_singleton_iff] at hy
    rw [hy]
    simpa using hhl0

end Main

end QRL6B
