import imbrie.QRM7W10A
import imbrie.QRM7W10B
import imbrie.QRM7W10E
import imbrie.QRFootW
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRL6
import imbrie.QPBXTCLinkF3

/-! # QRM7W10 · M7 W10 `BudShortR` at F3g after repair (R): assembly

Log: `QR_M7_CORESR_log.md` §4. New file; no existing file edited.

`w10_budShortR_of_charge`: `BudShortR` at `(zsQ₀, psProj)`, `prPaper K_A p'`, from the frozen charging
statement `W10ChargeR` and the proved leaves: the pure bin count (`w10_binCount`), the point ply W4
(`QRFootW.pointPlyV2_final`), the component packing (`w10_pack_F3g`) and the dyadic packing sum
(`w10_packSum`). Hypotheses: `0 ≤ K_A ≤ 331000`, `0 ≤ p' ≤ 6/5`, `13 ≤ B_sh` (both records have
`B_sh ≥ 1246.2`). The total comes out at `≤ 12.5 n`.

`W10ChargeR` (open): every short copy `v` is charged to a core `c v` of a family `U ⊆ csW` of cores in pairwise
distinct assignment components, with `g_v ≤ T₀ tg(c v)^{p'}`; its projected endpoint `pt v` lies in a window
`[P0, P0 + ⌈8 K_A⌉ tg(c v)]` of the component; and the copy's projected hull contains an interval of length
`⌈g_v/4⌉` through `pt v`. Route: `ShortRow` gives the endpoint and the cores; `c v` = a tag-maximal core of the
component; H1 (`compDiam_F3g`) bounds the endpoint spread by `4 K_A tg(c v)`; `piLip` transfers it to `π`;
`projLenR_F3g` gives the hull.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRM7

open PX.FH CLEx QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6 QPBXTCLink

section Pure
variable {L : ℕ}

/-- A short node of `clsNW` is not the root and not `zs`. -/
theorem w10_clsNW_short {H : List BirthRec} {rt : Option (SInfo L)} {tl : List (SInfo L × KRow)}
    {rs : List KRow} {zs ps : Prop} {pr : ClsPar} {tg : BirthRec → ℕ} {σ : SInfo L}
    (h : clsNW H rt tl rs zs ps pr tg σ = some .short) : rt ≠ some σ ∧ ¬ zs := by
  unfold clsNW at h
  split_ifs at h with h1 h2 h3 <;> (try simp only [Option.some.injEq, reduceCtorEq] at h)
  exact ⟨h1, h3⟩

end Pure

section Stmt
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **W10 charging (frozen 2026-12-09, open).** At every surviving term, the copies of class `short` at
`clsW (prPaper K_A p') zsQ₀ psProj` are charged to cores of a family `U` of cores of `csW` lying in pairwise
distinct assignment components, with the grade test, the projected window of width `⌈8 K_A⌉ tg`, and a
projected hull interval of length `⌈g/4⌉` through the charged point. -/
def W10ChargeR (P : DisorderLaw) (γ KA p' : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx), CapFail (F3g Crec P QUConst.qStar) γ L ω j i t →
      ∀ τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t,
        lEvalC τ ≠ 0 →
        ∃ (U : Finset BirthRec) (c : Fin (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).length → BirthRec)
          (pt : Fin (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).length → ℕ) (P0 : BirthRec → ℕ),
          (∀ u ∈ U, u ∈ csW (F3g Crec P QUConst.qStar) γ ω j i τ) ∧
          (∀ u ∈ U, ∀ u' ∈ U, u ≠ u' →
            ¬ Conn (csW (F3g Crec P QUConst.qStar) γ ω j i τ) KA (tgF (F3g Crec P QUConst.qStar) γ) u u') ∧
          ∀ v ∈ clsSet (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ)
              (effF (i := i) (t := t) (QPBXY.kTg Crec)
                (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
                  (psProj (F3g Crec P QUConst.qStar) γ)) τ) .short,
            c v ∈ U ∧ P0 (c v) ≤ pt v ∧
            pt v ≤ P0 (c v) + ⌈8 * KA⌉₊ * tgF (F3g Crec P QUConst.qStar) γ (c v) ∧
            (((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1.grade : ℝ) ≤
              max 1 (192 * KA) * (tgF (F3g Crec P QUConst.qStar) γ (c v) : ℝ) ^ p' ∧
            ∃ a a' : ℕ, a ≤ pt v ∧ pt v ≤ a' ∧
              (((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1.grade + 3) / 4 ≤ a' - a ∧
              ∀ u, a ≤ u → u ≤ a' →
                ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
                  (repF (F3g Crec P QUConst.qStar) γ L ω j i)
                  ((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1 u

end Stmt

section Asm
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- Per-component arithmetic: `144 W log₂ X + 216 X ≤ 4032 (8 K_A + 1) M (log₂ M + 1) + 216 T₀ M^{6/5}`. -/
theorem w10_cost_le {KA T0 : ℝ} (hKA : 0 ≤ KA) (hT1 : 0 ≤ T0) (hT : T0 ≤ 63552000) (M : ℕ) (hM : 1 ≤ M) :
    ((144 * (⌈8 * KA⌉₊ * M) * Nat.log 2 ⌊T0 * (M : ℝ) ^ (6 / 5 : ℝ)⌋₊ +
        216 * ⌊T0 * (M : ℝ) ^ (6 / 5 : ℝ)⌋₊ : ℕ) : ℝ) ≤
      4032 * (8 * KA + 1) * ((M : ℝ) * ((Nat.log 2 M : ℝ) + 1)) + 216 * T0 * (M : ℝ) ^ (6 / 5 : ℝ) := by
  set X := ⌊T0 * (M : ℝ) ^ (6 / 5 : ℝ)⌋₊ with hX
  set lm := Nat.log 2 M with hlm
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hXle : (X : ℝ) ≤ T0 * (M : ℝ) ^ (6 / 5 : ℝ) := Nat.floor_le (by positivity)
  -- `log₂ X ≤ 2 lm + 27`
  have hMlt : M < 2 ^ (lm + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hpow2 : (M : ℝ) ^ (6 / 5 : ℝ) ≤ (M : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hXlt : X < 2 ^ (2 * lm + 28) := by
    have h1 : ((M : ℝ)) ^ (2 : ℕ) < ((2 ^ (lm + 1) : ℕ) : ℝ) ^ (2 : ℕ) := by
      have : (M : ℝ) < ((2 ^ (lm + 1) : ℕ) : ℝ) := by exact_mod_cast hMlt
      exact pow_lt_pow_left₀ this (by positivity) (by norm_num)
    have h2 : (X : ℝ) < ((2 ^ (2 * lm + 28) : ℕ) : ℝ) := by
      have e : ((2 ^ (2 * lm + 28) : ℕ) : ℝ) = 2 ^ 26 * (((2 ^ (lm + 1) : ℕ) : ℝ)) ^ (2 : ℕ) := by
        push_cast; ring
      rw [e]
      have hT' : T0 < 2 ^ 26 := by norm_num; linarith
      have h3 : 0 ≤ (M : ℝ) ^ (6 / 5 : ℝ) := by positivity
      calc (X : ℝ) ≤ T0 * (M : ℝ) ^ (6 / 5 : ℝ) := hXle
        _ ≤ T0 * (M : ℝ) ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hpow2 hT1
        _ ≤ 2 ^ 26 * (M : ℝ) ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hT'.le (by positivity)
        _ < 2 ^ 26 * (((2 ^ (lm + 1) : ℕ) : ℝ)) ^ (2 : ℕ) := by
          apply mul_lt_mul_of_pos_left h1; norm_num
    exact_mod_cast h2
  have hlog : Nat.log 2 X ≤ 2 * lm + 27 := by
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · rw [h0]; simp
    · have := Nat.log_lt_of_lt_pow (b := 2) (by omega) hXlt
      omega
  have hlogR : (Nat.log 2 X : ℝ) ≤ 28 * ((lm : ℝ) + 1) := by
    have : ((Nat.log 2 X : ℕ) : ℝ) ≤ ((2 * lm + 27 : ℕ) : ℝ) := by exact_mod_cast hlog
    push_cast at this; linarith [(Nat.cast_nonneg lm : (0 : ℝ) ≤ lm)]
  have hceil : (⌈8 * KA⌉₊ : ℝ) ≤ 8 * KA + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  push_cast
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hl0 : (0 : ℝ) ≤ (Nat.log 2 X : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ (⌈8 * KA⌉₊ : ℝ) := Nat.cast_nonneg _
  have e1 : (144 : ℝ) * ((⌈8 * KA⌉₊ : ℝ) * M) * (Nat.log 2 X : ℝ) ≤
      144 * ((8 * KA + 1) * M) * (28 * ((lm : ℝ) + 1)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hceil hM0) (by norm_num)) hlogR hl0
    positivity
  have e2 : (144 : ℝ) * ((8 * KA + 1) * M) * (28 * ((lm : ℝ) + 1)) =
      4032 * (8 * KA + 1) * ((M : ℝ) * ((lm : ℝ) + 1)) := by ring
  linarith [e1, hXle]

/-- **W10: `BudShortR` at F3g, `(zsQ₀, psProj)`, from the charging statement.** -/
theorem w10_budShortR_of_charge {P : DisorderLaw} {γ KA p' : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (hKA : 0 ≤ KA) (hK : KA ≤ 331000) (hp : p' ≤ 6 / 5)
    (hB : 21 ≤ Crec.Bsh) (hC : W10ChargeR (Crec := Crec) P γ KA p') :
    BudShortR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
        (psProj (F3g Crec P QUConst.qStar) γ)) := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨U, c, pt, P0, hUcs, hUC, hV⟩ := hC L ω j i t hf τ hτ hne
  have hT0 : 0 ≤ max 1 (192 * KA) := le_trans zero_le_one (le_max_left _ _)
  have hT0' : max 1 (192 * KA) ≤ 63552000 := max_le (by norm_num) (by linarith)
  have hM : ∀ b : BirthRec, 1 ≤ tgF (F3g Crec P QUConst.qStar) γ b :=
    fun b => QRYC.aF_posg (Crec := Crec) (P := P) (q := QUConst.qStar) b.k
  -- facts on a short copy
  have hfact : ∀ v ∈ clsSet (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ)
      (effF (i := i) (t := t) (QPBXY.kTg Crec)
        (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
          (psProj (F3g Crec P QUConst.qStar) γ)) τ) .short,
      144 < ((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1.grade ∧
      rootInfo τ ≠ some ((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1 ∧
      ¬ QRL6V2.zsQ₀ Crec P γ L ω j i t τ ((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1 := by
    intro v hv
    have h := (Finset.mem_filter.mp hv).2
    change effC (QPBXY.kTg Crec) _ _ = some .short at h
    obtain ⟨-, hn0, hcl⟩ := (effC_some_iff (QPBXY.kTg Crec) (by decide)).mp h
    have hs := w10_clsNW_short hcl
    exact ⟨by have : (QPBXY.kTg Crec).n0 = 144 := rfl; omega, hs.1, hs.2⟩
  have hbin := w10_binCount (Fin (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).length) BirthRec
    (clsSet (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ)
      (effF (i := i) (t := t) (QPBXY.kTg Crec)
        (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
          (psProj (F3g Crec P QUConst.qStar) γ)) τ) .short) U
    (fun v => ((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1.grade) c pt
    (fun v u => ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
      (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1 u)
    P0 (fun u => ⌈8 * KA⌉₊ * tgF (F3g Crec P QUConst.qStar) γ u)
    (fun u => ⌊max 1 (192 * KA) * (tgF (F3g Crec P QUConst.qStar) γ u : ℝ) ^ (6 / 5 : ℝ)⌋₊)
    (fun v hv => (hV v hv).1) (fun v hv => ⟨(hV v hv).2.1, (hV v hv).2.2.1⟩)
    (fun v hv => (hV v hv).2.2.2.2)
    (by
      intro u b
      refine le_trans (Finset.card_le_card ?_)
        (QRFootW.pointPlyV2_final (Crec := Crec) P γ hγ L ω j i t hf τ hτ hne u b)
      intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
      obtain ⟨-, hr, hz⟩ := hfact v hv1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hz, hv2.1, hv2.2⟩)
    (by
      intro v hv
      refine ⟨(hfact v hv).1, Nat.le_floor ?_⟩
      have hg := (hV v hv).2.2.2.1
      have h1 : (1 : ℝ) ≤ (tgF (F3g Crec P QUConst.qStar) γ (c v) : ℝ) := by exact_mod_cast hM (c v)
      have h2 : (tgF (F3g Crec P QUConst.qStar) γ (c v) : ℝ) ^ p' ≤
          (tgF (F3g Crec P QUConst.qStar) γ (c v) : ℝ) ^ (6 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 hp
      exact hg.trans (mul_le_mul_of_nonneg_left h2 hT0))
  -- the packing sum over `U`
  obtain ⟨hs1, hs2⟩ := w10_packSum BirthRec U (tgF (F3g Crec P QUConst.qStar) γ)
    (145410 * grade (F3g Crec P QUConst.qStar) γ ω L j i) (10 ^ 16) (by norm_num) (fun u _ => hM u)
    (fun m => w10_pack_F3g hγ hKA hf τ U hUcs hUC m)
  have hn0 : (0 : ℝ) ≤ grade (F3g Crec P QUConst.qStar) γ ω L j i := Nat.cast_nonneg _
  have hbinR := (Nat.cast_le (α := ℝ)).mpr hbin
  rw [Nat.cast_sum, Nat.cast_sum] at hbinR
  have hcost : ∑ u ∈ U, ((144 * (⌈8 * KA⌉₊ * tgF (F3g Crec P QUConst.qStar) γ u) *
        Nat.log 2 ⌊max 1 (192 * KA) * (tgF (F3g Crec P QUConst.qStar) γ u : ℝ) ^ (6 / 5 : ℝ)⌋₊ +
        216 * ⌊max 1 (192 * KA) * (tgF (F3g Crec P QUConst.qStar) γ u : ℝ) ^ (6 / 5 : ℝ)⌋₊ : ℕ) : ℝ) ≤
      4032 * (8 * KA + 1) * ∑ u ∈ U, ((tgF (F3g Crec P QUConst.qStar) γ u : ℝ) *
          ((Nat.log 2 (tgF (F3g Crec P QUConst.qStar) γ u) : ℝ) + 1)) +
        216 * max 1 (192 * KA) * ∑ u ∈ U, (tgF (F3g Crec P QUConst.qStar) γ u : ℝ) ^ (6 / 5 : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ =>
      w10_cost_le hKA hT0 hT0' (tgF (F3g Crec P QUConst.qStar) γ u) (hM u)
  show _ ≤ (QPBXY.kTg Crec).Bsh * _
  have hBsh : (QPBXY.kTg Crec).Bsh = Crec.Bsh := rfl
  rw [hBsh]
  unfold gr
  have hA1 : 4032 * (8 * KA + 1) * (80 * (145410 * (grade (F3g Crec P QUConst.qStar) γ ω L j i : ℝ)) / 10 ^ 16)
      ≤ 13 * grade (F3g Crec P QUConst.qStar) γ ω L j i := by
    have : 4032 * (8 * KA + 1) * 80 * 145410 / 10 ^ 16 ≤ (13 : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    calc _ = (4032 * (8 * KA + 1) * 80 * 145410 / 10 ^ 16) * (grade (F3g Crec P QUConst.qStar) γ ω L j i : ℝ) := by
          ring
      _ ≤ 13 * grade (F3g Crec P QUConst.qStar) γ ω L j i := mul_le_mul_of_nonneg_right this hn0
  have hA2 : 216 * max 1 (192 * KA) * (40 * (145410 * (grade (F3g Crec P QUConst.qStar) γ ω L j i : ℝ)) / 10 ^ 16)
      ≤ 8 * grade (F3g Crec P QUConst.qStar) γ ω L j i := by
    have : 216 * max 1 (192 * KA) * 40 * 145410 / 10 ^ 16 ≤ (8 : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    calc _ = (216 * max 1 (192 * KA) * 40 * 145410 / 10 ^ 16) * (grade (F3g Crec P QUConst.qStar) γ ω L j i : ℝ) := by
          ring
      _ ≤ 8 * grade (F3g Crec P QUConst.qStar) γ ω L j i := mul_le_mul_of_nonneg_right this hn0
  have hk1 : (0 : ℝ) ≤ 4032 * (8 * KA + 1) := by positivity
  have hk2 : (0 : ℝ) ≤ 216 * max 1 (192 * KA) := by positivity
  have e1 := mul_le_mul_of_nonneg_left hs1 hk1
  have e2 := mul_le_mul_of_nonneg_left hs2 hk2
  have hB' : (21 : ℝ) * grade (F3g Crec P QUConst.qStar) γ ω L j i ≤
      Crec.Bsh * grade (F3g Crec P QUConst.qStar) γ ω L j i := mul_le_mul_of_nonneg_right hB hn0
  linarith

end Asm

end QRM7
