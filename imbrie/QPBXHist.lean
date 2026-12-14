import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPCBox
import imbrie.QPRaise
import imbrie.QPT1PriceCount
import imbrie.I1HistAdm

/-! # QPBXHist · the expansion-independent fields of `CountHyp`: box and local history (package BX)

Round QA (2026-12-07), package **BX**; log `QP_BX_log.md`.

The fields `box`, `hist_card`, `hist_bits` of `QPT2Code.CountHyp X …` do not read `X`. Here they are
proved from `FC.LegalRunHyp` and constant conditions:
* `box_actual`: `|Q| ≤ C_seed n` from CBOX's `QPCBox.boxLen` and `a_{j+1} ≤ n`;
* `adm_rHY`: the actual history is admissible (`FH.Adm`, from the start's empty register), via
  `I1OpRun.runHist_eq_I1Hist`, `I1HistAdm.fhAdm_runHist` and the admissibility of the oracles
  along the run (`QPRaise.runExtra_of_legal`);
* `hist_card_actual`, `hist_bits_actual`: the local history has `O(n)` births and its program
  `O(n)` field digits. The second uses that the history is **ordered** (clock, then `C` in endpoint
  order, `FH.Hist.Ordered`): the cursor moves of `histOps` within one clock go left to right, so
  they telescope (an amortized potential argument, `moves_pot`), and every other field of a birth of
  clock `k` is at most `G a_k`. Without the order the moves would cost `Θ(n log n)` bits. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QPT2Cat QPT2Cover QPT2Code

namespace QPBX

variable {F : QPRun.RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-! ## The box -/

/-- `|Qu e| = |Q_g|` (the key's box is `Q_g` with one more site on the left). -/
theorem card_Qu_key (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    (Qu (key F γ ω L j i)).card =
      (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len := by
  rw [card_Qu, mQ]
  have hlen : ((boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len : ℤ) + 1 =
      CD.hi (key F γ ω L j i) - CD.lo (key F γ ω L j i) + 1 := by
    simp only [key, QPEvents.regKey, CD.lo, CD.hi, Birth.Geometry.Ival.len,
      Birth.Geometry.Ival.hi]
    push_cast
    ring
  omega

/-- **The field `box` of `CountHyp`** (`c_Q = C_seed`), from CBOX's `boxLen`: `|Q| ≤ C_seed a_{j+1}
≤ C_seed n`. -/
theorem box_actual (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ((Qu (key F γ ω L j i)).card : ℝ) ≤ (Cseed : ℝ) * grade F γ ω L j i := by
  intro L ω j i t hf
  have hb := QPCBox.boxLen h hR1 hS L ω hf.1 hf.2.1 j i hf.2.2.1
  have hs := scale_le_grade h hf.1 hf.2.2.1
  have he : CD.scale (key F γ ω L j i) = (F.P γ).a (j + 1) := rfl
  rw [he] at hs
  rw [card_Qu_key]
  have : Cseed * (F.P γ).a (j + 1) ≤ Cseed * grade F γ ω L j i := Nat.mul_le_mul_left _ hs
  exact_mod_cast hb.trans this

/-! ## The actual history is admissible -/

/-- The actual history of the first `N` steps. -/
abbrev Hact (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (N : ℕ) : PX.FH.Hist :=
  FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) N

/-- **The actual history is admissible** (`FH.Adm` from the empty register, upstream's T1-4 through
`I1HistAdm.fhAdm_runHist`), on the unit box. -/
theorem adm_rHY (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L N : ℕ) :
    ∃ g : ℕ → PP.Iv → PP.Iv, PX.FH.Adm (PX.FH.FPar.ofReg F.par) g (fun _ _ => true) PX.FH.CC.empty
      (Hact F γ L ω N) := by
  set Y0 := I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)
  set R0 := PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par
  have hk : Y0.st.k = 1 := rfl
  have he := I1OpRun.runHist_eq_I1Hist (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) Y0 R0 hk N
  have hWF : PP.WFReg F.par 0 R0 := by
    have h0 := (QPFacts.run_inv h hω L 0).2.2
    rw [QPRun.RuleFam.runAt,
      I1OpRun.runStW_reg (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) Y0 R0 hk 0] at h0
    exact h0
  have hO : I1HistAdm.OrAdm F.par
      (I1OpRun.runOracles (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) Y0 R0) R0 N := by
    intro j _
    rw [← I1OpRun.runStW_reg (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) Y0 R0 hk j]
    exact (QPRaise.runExtra_of_legal h).adm L ω hω j
  obtain ⟨g, hA⟩ := I1HistAdm.fhAdm_runHist F.par _ R0 hWF N hO
  rw [PX.FH.startReg_cc] at hA
  refine ⟨g, ?_⟩
  have : Hact F γ L ω N = I1Hist.runHist F.par
      (I1OpRun.runOracles (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) Y0 R0) R0 N := he
  rw [this]
  exact hA

/-! ## Binary digits -/

theorem lt_pow_nbits (m : ℕ) : m < 2 ^ nbits m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [nbits]
    | succ m =>
      rw [nbits, pow_succ]
      have := ih ((m + 1) / 2) (by omega)
      omega

theorem nbits_mono {x y : ℕ} (h : x ≤ y) : nbits x ≤ nbits y :=
  nbits_le_of_lt_pow (lt_of_le_of_lt h (lt_pow_nbits y))

theorem nbits_mul_le (x y : ℕ) : nbits (x * y) ≤ nbits x + nbits y := by
  apply nbits_le_of_lt_pow
  rw [pow_add]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · calc x * y < 2 ^ nbits x * y := Nat.mul_lt_mul_of_pos_right (lt_pow_nbits x) hy
      _ ≤ 2 ^ nbits x * 2 ^ nbits y :=
          Nat.mul_le_mul_left _ (lt_pow_nbits y).le

theorem nbits_le_succ_half (x : ℕ) : nbits x ≤ 1 + nbits (x / 2) := by
  cases x with
  | zero => simp [nbits]
  | succ m => rw [nbits]; omega

theorem nbits_shift (b : ℕ) : ∀ d : ℕ, nbits d ≤ b + nbits (d / 2 ^ b) := by
  induction b with
  | zero => intro d; simp
  | succ b ih =>
    intro d
    have h1 := ih d
    have h2 := nbits_le_succ_half (d / 2 ^ b)
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h2
    omega

/-- **`nbits d ≤ nbits s + d/s`** for `s ≥ 1`. -/
theorem nbits_le_add_div (d s : ℕ) (hs : 1 ≤ s) :
    (nbits d : ℝ) ≤ nbits s + (d : ℝ) / s := by
  have h1 := nbits_shift (nbits s) d
  have h2 := nbits_le_self (d / 2 ^ nbits s)
  have h3 : ((d / 2 ^ nbits s : ℕ) : ℝ) ≤ (d : ℝ) / s :=
    (Nat.cast_div_le (m := d) (n := 2 ^ nbits s)).trans <|
      div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by exact_mod_cast hs)
        (by exact_mod_cast (lt_pow_nbits s).le)
  have h4 : nbits d ≤ nbits s + d / 2 ^ nbits s := h1.trans (Nat.add_le_add_left h2 _)
  have h5 : (nbits d : ℝ) ≤ nbits s + ((d / 2 ^ nbits s : ℕ) : ℝ) := by exact_mod_cast h4
  exact h5.trans (add_le_add le_rfl h3)

/-! ## The digits of the history program: moves and births -/

open PX.FH (BirthRec)

/-- The digits of the cursor moves of `histOps` from `c`. -/
def mvN : ℤ → List BirthRec → ℕ
  | _, [] => 0
  | c, r :: rs => nbits (r.C.lo - c).natAbs + mvN r.C.lo rs

/-- The digits of the fields of the birth operation of a record. -/
def fbB (r : BirthRec) : ℕ :=
  fbits (.birth r.k (relIv r.C.lo r.C) (relIv r.C.lo r.B) (relIv r.C.lo r.S) false)

theorem histOps_fbits_eq : ∀ (H : List BirthRec) (c : ℤ),
    ((histOps (fun _ => false) c H).map fbits).sum = mvN c H + (H.map fbB).sum
  | [], _ => rfl
  | r :: rs, c => by
    simp only [histOps, List.map_cons, List.sum_cons, histOps_fbits_eq rs, mvN, fbB, fbits]
    ring

theorem natAbs_cast (x : ℤ) : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- The width of the window of the starts of clock `k`: `(qh − ql) + 2 g k`. -/
def wd (ql qh : ℤ) (g : ℕ → ℕ) (k : ℕ) : ℝ := ((qh : ℝ) - ql) + 2 * (g k : ℝ)

/-- The order of a history (`FH.Hist.Ordered`), unfolded. -/
abbrev Ord' (rs : List BirthRec) : Prop :=
  rs.Pairwise fun r r' => r.k < r'.k ∨ (r.k = r'.k ∧ r.C.lexLT r'.C = true)

/-- **The moves, amortized** (potential `(qh + g k₀ − c)/s_{k₀}`): for an ordered list whose records
of clock `k` start in `[ql − g k, qh + g k]` (`g` monotone), clocks `< j`, cursor `c` in the window of
clock `k₀ ≤` every clock, and `c ≤` every start of clock `k₀`. -/
theorem moves_pot (ql qh : ℤ) (hq : ql ≤ qh) (g : ℕ → ℕ) (hg : Monotone g) (s : ℕ → ℕ)
    (hs : ∀ k, 1 ≤ s k) (j : ℕ) : ∀ (rs : List BirthRec) (k0 : ℕ) (c : ℤ), Ord' rs →
      (∀ r ∈ rs, ql - g r.k ≤ r.C.lo ∧ r.C.lo ≤ qh + g r.k ∧ r.k < j ∧ k0 ≤ r.k ∧
        (r.k = k0 → c ≤ r.C.lo)) →
      ql - g k0 ≤ c → c ≤ qh + g k0 →
      (mvN c rs : ℝ) ≤ (rs.map fun r => (nbits (s r.k) : ℝ)).sum +
        ((qh : ℝ) + g k0 - c) / s k0 + ∑ k ∈ Finset.Ioo k0 j, 2 * wd ql qh g k / s k := by
  have hqR : (ql : ℝ) ≤ qh := by exact_mod_cast hq
  have hterm0 : ∀ k, 0 ≤ 2 * wd ql qh g k / s k := fun k => by
    have hsk : (0 : ℝ) < s k := by exact_mod_cast hs k
    have hwd : (0 : ℝ) ≤ wd ql qh g k :=
      add_nonneg (sub_nonneg.mpr hqR) (mul_nonneg zero_le_two (Nat.cast_nonneg _))
    exact div_nonneg (mul_nonneg zero_le_two hwd) hsk.le
  intro rs
  induction rs with
  | nil =>
    intro k0 c _ _ _ h2
    simp only [mvN, Nat.cast_zero, List.map_nil, List.sum_nil, zero_add]
    have hs0 : (0 : ℝ) < s k0 := by exact_mod_cast hs k0
    have h2' : (c : ℝ) ≤ qh + g k0 := by exact_mod_cast h2
    have hsum : 0 ≤ ∑ k ∈ Finset.Ioo k0 j, 2 * wd ql qh g k / s k :=
      Finset.sum_nonneg fun k _ => hterm0 k
    exact add_nonneg (div_nonneg (sub_nonneg.mpr h2') hs0.le) hsum
  | cons r rs ih =>
    intro k0 c hp hr h1 h2
    obtain ⟨hr1, hr2, hrj, hrk, hrc⟩ := hr r List.mem_cons_self
    unfold Ord' at hp
    rw [List.pairwise_cons] at hp
    have hs0 : (0 : ℝ) < s r.k := by exact_mod_cast hs r.k
    have hcost := nbits_le_add_div (r.C.lo - c).natAbs (s r.k) (hs r.k)
    rw [natAbs_cast] at hcost
    have hrest : ∀ r' ∈ rs, ql - g r'.k ≤ r'.C.lo ∧ r'.C.lo ≤ qh + g r'.k ∧ r'.k < j ∧
        r.k ≤ r'.k ∧ (r'.k = r.k → r.C.lo ≤ r'.C.lo) := by
      intro r' hr'
      obtain ⟨a1, a2, a3, -, -⟩ := hr r' (List.mem_cons_of_mem _ hr')
      have hpr := hp.1 r' hr'
      refine ⟨a1, a2, a3, ?_, ?_⟩
      · rcases hpr with h | ⟨h, -⟩ <;> omega
      · intro hk
        rcases hpr with h | ⟨-, h⟩
        · omega
        · simp only [PP.Iv.lexLT, decide_eq_true_eq] at h; omega
    have ih' := ih r.k r.C.lo hp.2 hrest hr1 hr2
    simp only [mvN, List.map_cons, List.sum_cons, Nat.cast_add]
    have q1 : (ql : ℝ) - g r.k ≤ r.C.lo := by exact_mod_cast hr1
    have q2 : (r.C.lo : ℝ) ≤ qh + g r.k := by exact_mod_cast hr2
    have q3 : (ql : ℝ) - g k0 ≤ c := by exact_mod_cast h1
    have q4 : (c : ℝ) ≤ qh + g k0 := by exact_mod_cast h2
    have hs00 : (0 : ℝ) < s k0 := by exact_mod_cast hs k0
    rcases Nat.lt_or_ge k0 r.k with hlt | hge
    · -- a new clock: pay the jump and the new potential with the term of clock `r.k`
      have hgk : (g k0 : ℝ) ≤ g r.k := by exact_mod_cast hg hlt.le
      have hd : |((r.C.lo - c : ℤ) : ℝ)| ≤ wd ql qh g r.k := by
        unfold wd; push_cast; rw [abs_le]; constructor <;> linarith only [q1, q2, q3, q4, hgk]
      have hphi : (qh : ℝ) + g r.k - r.C.lo ≤ wd ql qh g r.k := by
        unfold wd; linarith only [q1]
      have hsplit : 2 * wd ql qh g r.k / s r.k +
          ∑ k ∈ Finset.Ioo r.k j, 2 * wd ql qh g k / s k ≤
            ∑ k ∈ Finset.Ioo k0 j, 2 * wd ql qh g k / s k := by
        have hmem : r.k ∈ Finset.Ioo k0 j := Finset.mem_Ioo.mpr ⟨hlt, hrj⟩
        have hsub : insert r.k (Finset.Ioo r.k j) ⊆ Finset.Ioo k0 j := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hmem
          · rw [Finset.mem_Ioo] at hx ⊢; omega
        have hnot : r.k ∉ Finset.Ioo r.k j := by simp
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun k => 2 * wd ql qh g k / s k)
          (fun k _ _ => hterm0 k)
        rwa [Finset.sum_insert hnot] at this
      have e1 : |((r.C.lo - c : ℤ) : ℝ)| / s r.k ≤ wd ql qh g r.k / s r.k :=
        div_le_div_of_nonneg_right hd hs0.le
      have e2 : ((qh : ℝ) + g r.k - r.C.lo) / s r.k ≤ wd ql qh g r.k / s r.k :=
        div_le_div_of_nonneg_right hphi hs0.le
      have e3 : 0 ≤ ((qh : ℝ) + g k0 - c) / s k0 := div_nonneg (sub_nonneg.mpr q4) hs00.le
      have e4 : 2 * wd ql qh g r.k / s r.k = wd ql qh g r.k / s r.k + wd ql qh g r.k / s r.k := by
        ring
      linarith only [hcost, ih', hsplit, e1, e2, e3, e4]
    · -- the same clock: the move goes right and the potential pays it
      have hk : r.k = k0 := le_antisymm hge hrk
      have hcle := hrc hk
      subst hk
      have hcle' : (c : ℝ) ≤ r.C.lo := by exact_mod_cast hcle
      have hd : |((r.C.lo - c : ℤ) : ℝ)| = (r.C.lo : ℝ) - c := by
        push_cast; exact abs_of_nonneg (sub_nonneg.mpr hcle')
      rw [hd] at hcost
      have e : ((r.C.lo : ℝ) - c) / s r.k + ((qh : ℝ) + g r.k - r.C.lo) / s r.k =
          ((qh : ℝ) + g r.k - c) / s r.k := by
        rw [← add_div]; ring_nf
      linarith only [hcost, ih', e]

/-! ## The number of local births -/

/-- The constant `h_O = c_Q/(A(1 − q^{1−p})) + (2G/A + 1) q/(q − 1)` (`q = q_-`), T1B's tag budget
per unit of `n`. -/
def hOf (par : PP.RegParams) (cQ : ℝ) : ℝ :=
  cQ / (par.A * (1 - par.qm ^ (1 - par.p))) + (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1))

/-- The clocks of the actual history of `N` steps are `< N`. -/
theorem clock_lt (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (N : ℕ) :
    ∀ r ∈ Hact F γ L ω N, r.k < N :=
  I1OpRun.runHist_clock _ _ _ _ _ N

/-- **The local history has at most T1B's tag budget of births** (each birth weighs
`a_{k+1} ≥ 1` in `QPT1PriceCount.locKey_mem`). -/
theorem len_locHist_le (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (e : CD.Key) :
    ((locHist F γ L ω j e).length : ℝ) ≤ QPT1PriceCount.budget F.par (QIv e) j := by
  obtain ⟨g, hA⟩ := adm_rHY h hω L j
  have hm := QPT1PriceCount.locKey_mem (Q := QIv e) (t := j) hA
  have hm2 := (Finset.mem_filter.mp hm).2
  set H := Hact F γ L ω j
  have hbef : (H.restrict (QIv e)).before j = H.restrict (QIv e) := by
    unfold PX.FH.Hist.before
    refine List.filter_eq_self.mpr fun r hr => ?_
    have : r ∈ H := (List.mem_filter.mp hr).1
    simpa using clock_lt F γ L ω j r this
  have hnd : (H.restrict (QIv e)).Nodup :=
    I1Hist.Ordered.nodup (List.Pairwise.filter _ hA.ordered)
  have hlen : (locHist F γ L ω j e).length = (QPT1PriceCount.locKey (QIv e) j H).card := by
    unfold QPT1PriceCount.locKey
    rw [Finset.card_image_of_injective _ QPT1PriceCount.code_injective, hbef,
      List.toFinset_card_of_nodup hnd]
    rfl
  have hcard : ((QPT1PriceCount.locKey (QIv e) j H).card : ℝ) ≤
      ((∑ c ∈ QPT1PriceCount.locKey (QIv e) j H, QPT1PriceCount.wt F.par c : ℕ) : ℝ) := by
    have : (QPT1PriceCount.locKey (QIv e) j H).card ≤
        ∑ c ∈ QPT1PriceCount.locKey (QIv e) j H, QPT1PriceCount.wt F.par c := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun c _ => F.par.a_pos _
    exact_mod_cast this
  rw [hlen]
  exact hcard.trans hm2

/-- `a_j ≤ n` and `j + 1 ≤ n` on a capped shell (`a_j ≤ a_{j+1} = scale ≤ grade`). -/
theorem a_le_grade (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) :
    (F.par.a j : ℝ) ≤ grade F γ ω L j i ∧ (j : ℝ) + 1 ≤ grade F γ ω L j i := by
  have hgr : (F.P γ).a (j + 1) ≤ grade F γ ω L j i := scale_le_grade h hf.1 hf.2.2.1
  rw [h.sched.a] at hgr
  have hm := QPT1PriceCount.strictMono_a F.par
  have h1 : F.par.a j ≤ F.par.a (j + 1) := hm.monotone (Nat.le_succ j)
  have h2 : j + 1 ≤ F.par.a (j + 1) := by simpa using hm.id_le (j + 1)
  exact ⟨by exact_mod_cast h1.trans hgr, by exact_mod_cast h2.trans hgr⟩

/-- `|Q| = Q.hi − Q.lo ≤ C_seed n` for the key's interval `QIv`. -/
theorem Qw_le (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed) {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) :
    ((((QIv (key F γ ω L j i)).hi - (QIv (key F γ ω L j i)).lo : ℤ) : ℝ) ≤
      Cseed * grade F γ ω L j i) := by
  set e := key F γ ω L j i
  have hQe : (((QIv e).hi - (QIv e).lo : ℤ) : ℝ) ≤ ((Qu e).card : ℝ) := by
    rw [card_Qu, mQ]
    have : (QIv e).hi - (QIv e).lo ≤ ((CD.hi e - CD.lo e).toNat : ℤ) := by
      simp only [QIv]; omega
    exact_mod_cast this
  exact hQe.trans (box_actual h hR1 hS L ω j i t hf)

/-- **T1B's tag budget is at most `h_O n`** on a capped shell. -/
theorem budget_le_grade (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed) {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) :
    QPT1PriceCount.budget F.par (QIv (key F γ ω L j i)) j ≤
      hOf F.par Cseed * grade F γ ω L j i := by
  set e := key F γ ω L j i
  set par := F.par
  have h2 := QPT1PriceCount.budget_le par (QIv e) j
  have hQ := Qw_le h hR1 hS hf
  have hsg := (a_le_grade h hf).1
  have hA := QPT1PriceCount.A_pos par
  have hG := QPT1PriceCount.G_pos par
  have hq := par.qm_gt
  have hp := par.p_gt
  have hr1 : par.qm ^ (1 - par.p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq (sub_neg.mpr hp)
  have hD : 0 < par.A * (1 - par.qm ^ (1 - par.p)) := mul_pos hA (sub_pos.mpr hr1)
  have hc : 0 ≤ (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1)) :=
    mul_nonneg (add_nonneg (div_nonneg (mul_nonneg zero_le_two hG.le) hA.le) zero_le_one)
      (div_nonneg (zero_le_one.trans hq.le) (sub_nonneg.mpr hq.le))
  have e1 : (((QIv e).hi - (QIv e).lo : ℤ) : ℝ) / (par.A * (1 - par.qm ^ (1 - par.p))) ≤
      Cseed / (par.A * (1 - par.qm ^ (1 - par.p))) * grade F γ ω L j i := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hQ hD.le
  have e2 : (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1) * par.a j) ≤
      (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1)) * grade F γ ω L j i := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hsg hc
  rw [hOf, add_mul]
  exact h2.trans (add_le_add e1 e2)

/-- **The field `hist_card` of `CountHyp`**, `h_O = hOf F.par C_seed`: `|H_Q| ≤ |Q|/(A(1−q^{1−p}))
+ (2G/A+1) q/(q−1) a_j` (T1B's `budget_le`), with `|Q| ≤ C_seed n` and `a_j ≤ a_{j+1} ≤ n`. -/
theorem hist_card_actual (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ((locHist F γ L ω j (key F γ ω L j i)).length : ℝ) ≤
          hOf F.par Cseed * grade F γ ω L j i := by
  intro L ω j i t hf
  exact (len_locHist_le h hf.1 L j _).trans (budget_le_grade h hR1 hS hf)

/-! ## The digits of the local history program -/

/-- The guard bound of clock `k`: `g_k = ⌊G a_{k+1}⌋` (`FH.FPar.ofReg`'s `gl (a k)`). -/
def gG (par : PP.RegParams) (k : ℕ) : ℕ := ⌊par.G * (par.a (k + 1) : ℝ)⌋₊

theorem gG_mono (par : PP.RegParams) : Monotone (gG par) := fun x y hxy => by
  unfold gG
  apply Nat.floor_mono
  have := (QPT1PriceCount.strictMono_a par).monotone (Nat.succ_le_succ hxy)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (QPT1PriceCount.G_pos par).le

theorem gG_le (par : PP.RegParams) (k : ℕ) : (gG par k : ℝ) ≤ par.G * par.a (k + 1) :=
  Nat.floor_le (mul_nonneg (QPT1PriceCount.G_pos par).le (Nat.cast_nonneg _))

/-- **The moves from a cursor `c ∈ [ql, qh]`** (`s k ≥ 2^M`): the first move costs at most
`M + W/2^M` digits (`W ≥ wd k`), the potential left after it at most `W/2^M`, the rest is
`moves_pot`. -/
theorem mvN_le (ql qh : ℤ) (hq : ql ≤ qh) (g : ℕ → ℕ) (hg : Monotone g) (s : ℕ → ℕ) (M : ℕ)
    (hsM : ∀ k, 2 ^ M ≤ s k) (j : ℕ) (W : ℝ) (hW0 : 0 ≤ W) (hW : ∀ k < j, wd ql qh g k ≤ W)
    (c : ℤ) (hc1 : ql ≤ c) (hc2 : c ≤ qh) (rs : List BirthRec) (hord : Ord' rs)
    (hpos : ∀ r ∈ rs, ql - g r.k ≤ r.C.lo ∧ r.C.lo ≤ qh + g r.k ∧ r.k < j) :
    (mvN c rs : ℝ) ≤ (rs.map fun r => (nbits (s r.k) : ℝ)).sum + M + 2 * (W / 2 ^ M) +
      ∑ k ∈ Finset.range j, 2 * wd ql qh g k / s k := by
  have hs : ∀ k, 1 ≤ s k := fun k => (Nat.one_le_two_pow).trans (hsM k)
  have hM0 : (0 : ℝ) < 2 ^ M := pow_pos zero_lt_two M
  have hWM : 0 ≤ W / 2 ^ M := div_nonneg hW0 hM0.le
  have hMn : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hqR : (ql : ℝ) ≤ qh := by exact_mod_cast hq
  have hwd0 : ∀ k, 0 ≤ wd ql qh g k := fun k =>
    add_nonneg (sub_nonneg.mpr hqR) (mul_nonneg zero_le_two (Nat.cast_nonneg _))
  have hterm0 : ∀ k, 0 ≤ 2 * wd ql qh g k / s k := fun k =>
    div_nonneg (mul_nonneg zero_le_two (hwd0 k)) (Nat.cast_nonneg _)
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range j, 2 * wd ql qh g k / s k :=
    Finset.sum_nonneg fun k _ => hterm0 k
  cases rs with
  | nil =>
    simp only [mvN, Nat.cast_zero, List.map_nil, List.sum_nil, zero_add]
    linarith only [hMn, hWM, hsum0]
  | cons r rs =>
    unfold Ord' at hord
    rw [List.pairwise_cons] at hord
    obtain ⟨h1, h2, h3⟩ := hpos r List.mem_cons_self
    have hpot := moves_pot ql qh hq g hg s hs j rs r.k r.C.lo hord.2 (fun r' hr' => by
      obtain ⟨a1, a2, a3⟩ := hpos r' (List.mem_cons_of_mem _ hr')
      have ho := hord.1 r' hr'
      refine ⟨a1, a2, a3, ?_, fun hk => ?_⟩
      · rcases ho with ho | ho <;> omega
      · rcases ho with ho | ⟨_, ho⟩
        · omega
        · simp only [PP.Iv.lexLT, decide_eq_true_eq] at ho; omega) h1 h2
    have hW1 := hW r.k h3
    have h1' : (ql : ℝ) - g r.k ≤ r.C.lo := by exact_mod_cast h1
    have h2' : (r.C.lo : ℝ) ≤ qh + g r.k := by exact_mod_cast h2
    have hc1' : (ql : ℝ) ≤ c := by exact_mod_cast hc1
    have hc2' : (c : ℝ) ≤ qh := by exact_mod_cast hc2
    -- the first move
    have hm1 : (nbits (r.C.lo - c).natAbs : ℝ) ≤ M + W / 2 ^ M := by
      set d := (r.C.lo - c).natAbs
      have a1 := nbits_shift M d
      have a2 := nbits_le_self (d / 2 ^ M)
      have a3 : ((d / 2 ^ M : ℕ) : ℝ) ≤ (d : ℝ) / 2 ^ M := by
        simpa using Nat.cast_div_le (m := d) (n := 2 ^ M) (α := ℝ)
      have a4 : (d : ℝ) ≤ W := by
        rw [natAbs_cast]
        refine le_trans ?_ hW1
        unfold wd; push_cast; rw [abs_le]
        have hg' : (0 : ℝ) ≤ g r.k := Nat.cast_nonneg _
        constructor <;> linarith only [h1', h2', hc1', hc2', hg']
      have a5 : (d : ℝ) / 2 ^ M ≤ W / 2 ^ M := div_le_div_of_nonneg_right a4 hM0.le
      have a7 : nbits d ≤ M + d / 2 ^ M := a1.trans (Nat.add_le_add_left a2 _)
      have a6 : (nbits d : ℝ) ≤ M + ((d / 2 ^ M : ℕ) : ℝ) := by exact_mod_cast a7
      exact a6.trans (add_le_add le_rfl (a3.trans a5))
    -- the potential left
    have hp1 : ((qh : ℝ) + g r.k - r.C.lo) / s r.k ≤ W / 2 ^ M := by
      have hsk : (2 : ℝ) ^ M ≤ s r.k := by exact_mod_cast hsM r.k
      refine (div_le_div_of_nonneg_left (sub_nonneg.mpr h2') hM0 hsk).trans ?_
      refine div_le_div_of_nonneg_right ?_ hM0.le
      refine le_trans ?_ hW1
      unfold wd; linarith only [h1']
    have hIoo : ∑ k ∈ Finset.Ioo r.k j, 2 * wd ql qh g k / s k ≤
        ∑ k ∈ Finset.range j, 2 * wd ql qh g k / s k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_range.mpr (Finset.mem_Ioo.mp hk).2) (fun k _ _ => hterm0 k)
    simp only [mvN, Nat.cast_add, List.map_cons, List.sum_cons]
    have hnb : (0 : ℝ) ≤ nbits (s r.k) := Nat.cast_nonneg _
    linarith only [hm1, hp1, hpot, hIoo, hnb]

/-- The local history is ordered. -/
theorem ord_locHist (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (e : CD.Key) : Ord' (locHist F γ L ω j e) := by
  obtain ⟨g, hA⟩ := adm_rHY h hω L j
  exact List.Pairwise.filter _ hA.ordered

/-- The facts on one local birth: clock `< j`, `C ⊆ B ⊆ S`, `S` meets `Q`, `|S| ≤ g_k`. -/
theorem rec_facts (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (e : CD.Key) : ∀ r ∈ locHist F γ L ω j e,
      r.k < j ∧ r.C.Sub r.B ∧ r.B.Sub r.S ∧ r.S.Meets (QIv e) ∧ r.S.len ≤ gG F.par r.k := by
  obtain ⟨g, hA⟩ := adm_rHY h hω L j
  intro r hr
  have hr' := List.mem_filter.mp hr
  have hok := hA.recs r hr'.1
  exact ⟨clock_lt F γ L ω j r hr'.1, hok.CB, hok.BS, by simpa using hr'.2, hok.glen⟩

/-- The digits of a birth operation: `nbits k + ` five fields, each at most `|S| ≤ g` (the start of
`C` relative to itself is `0`). -/
theorem fbB_le (r : BirthRec) (g : ℕ) (hCB : r.C.Sub r.B) (hBS : r.B.Sub r.S) (hg : r.S.len ≤ g) :
    fbB r ≤ r.k + 5 * g := by
  unfold fbB relIv
  simp only [fbits, sub_self, Int.natAbs_zero, PP.Iv.Sub, PP.Iv.len] at hCB hBS hg ⊢
  have n0 : nbits 0 = 0 := by simp [nbits]
  have hC := r.C.le
  have hB := r.B.le
  have hS := r.S.le
  have hg' : r.S.hi - r.S.lo ≤ (g : ℤ) := by
    have h1 : ((r.S.hi - r.S.lo + 1).toNat : ℤ) ≤ g := Int.ofNat_le.mpr hg
    rw [Int.toNat_of_nonneg (by omega)] at h1
    omega
  have d1 : (r.C.hi - r.C.lo).toNat ≤ g := Int.toNat_le.mpr (by omega)
  have d2 : (r.B.lo - r.C.lo).natAbs ≤ g :=
    Int.ofNat_le.mp (by rw [Int.natCast_natAbs, abs_le]; exact ⟨by omega, by omega⟩)
  have d3 : (r.B.hi - r.B.lo).toNat ≤ g := Int.toNat_le.mpr (by omega)
  have d4 : (r.S.lo - r.C.lo).natAbs ≤ g :=
    Int.ofNat_le.mp (by rw [Int.natCast_natAbs, abs_le]; exact ⟨by omega, by omega⟩)
  have d5 : (r.S.hi - r.S.lo).toNat ≤ g := Int.toNat_le.mpr hg'
  have m0 := nbits_le_self r.k
  have m1 := (nbits_le_self _).trans d1
  have m2 := (nbits_le_self _).trans d2
  have m3 := (nbits_le_self _).trans d3
  have m4 := (nbits_le_self _).trans d4
  have m5 := (nbits_le_self _).trans d5
  clear hCB hBS hg hC hB hS hg' d1 d2 d3 d4 d5
  omega

/-- `h_B = (M + 3 + 5G) h_O + M + (2c_Q + 4G + 2c_Q/(1 − 1/q) + 4G)/2^M` (`q = q_-`; `M` is the
free shift of the potential's scale `s_k = 2^M a_{k+1}`). -/
def hBOf (par : PP.RegParams) (cQ : ℝ) (M : ℕ) : ℝ :=
  ((M : ℝ) + 3 + 5 * par.G) * hOf par cQ + M +
    (2 * cQ + 4 * par.G + 2 * cQ / (1 - par.qm⁻¹) + 4 * par.G) / 2 ^ M

/-- The weights `a_{k+1}` of the local births sum to at most T1B's tag budget. -/
theorem sum_a_locHist_le (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (e : CD.Key) :
    ((locHist F γ L ω j e).map fun r => (F.par.a (r.k + 1) : ℝ)).sum ≤
      QPT1PriceCount.budget F.par (QIv e) j := by
  obtain ⟨g, hA⟩ := adm_rHY h hω L j
  have hm := QPT1PriceCount.locKey_mem (Q := QIv e) (t := j) hA
  have hm2 := (Finset.mem_filter.mp hm).2
  set H := Hact F γ L ω j
  have hbef : (H.restrict (QIv e)).before j = H.restrict (QIv e) := by
    unfold PX.FH.Hist.before
    refine List.filter_eq_self.mpr fun r hr => ?_
    have : r ∈ H := (List.mem_filter.mp hr).1
    simpa using clock_lt F γ L ω j r this
  have hnd : (H.restrict (QIv e)).Nodup :=
    I1Hist.Ordered.nodup (List.Pairwise.filter _ hA.ordered)
  have e1 : ((locHist F γ L ω j e).map fun r => F.par.a (r.k + 1)).sum =
      ∑ c ∈ QPT1PriceCount.locKey (QIv e) j H, QPT1PriceCount.wt F.par c := by
    change ((H.restrict (QIv e)).map fun r => F.par.a (r.k + 1)).sum = _
    unfold QPT1PriceCount.locKey
    rw [Finset.sum_image (fun x _ y _ hxy => QPT1PriceCount.code_injective hxy), hbef]
    exact (List.sum_toFinset (fun r => F.par.a (r.k + 1)) hnd).symm
  have e2 : ((locHist F γ L ω j e).map fun r => (F.par.a (r.k + 1) : ℝ)).sum =
      ((∑ c ∈ QPT1PriceCount.locKey (QIv e) j H, QPT1PriceCount.wt F.par c : ℕ) : ℝ) := by
    rw [← e1, Nat.cast_list_sum, List.map_map]
    rfl
  rw [e2]
  exact hm2

/-- **The field `hist_bits` of `CountHyp`**, `h_B = hBOf F.par C_seed M` for any `M`: the births cost
`≤ (1 + 5G) a_{k+1}` digits each and the moves are amortized (`mvN_le` with `s_k = 2^M a_{k+1}`), so
`histBits ≤ (M + 3 + 5G) Σ a_{k+1} + M + (2|Q| + 4G a_j + 2|Q|/(1 − 1/q) + 4G j)/2^M ≤ h_B n`. -/
theorem hist_bits_actual (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed) (M : ℕ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        (histBits F γ L ω j (key F γ ω L j i) : ℝ) ≤
          hBOf F.par Cseed M * grade F γ ω L j i := by
  intro L ω j i t hf
  set e := key F γ ω L j i
  set par := F.par
  set Hl := locHist F γ L ω j e
  have hfacts := rec_facts h hf.1 L j e
  have hsa := sum_a_locHist_le h hf.1 L j e
  have hbud := budget_le_grade h hR1 hS hf
  obtain ⟨haj, hj⟩ := a_le_grade h hf
  have hQ := Qw_le h hR1 hS hf
  have hG := QPT1PriceCount.G_pos par
  have hq1 := par.qm_gt
  set ql := (QIv e).lo
  set qh := (QIv e).hi
  have hq : ql ≤ qh := (QIv e).le
  have hqR : (ql : ℝ) ≤ qh := by exact_mod_cast hq
  push_cast at hQ
  set n := grade F γ ω L j i
  have hsplit : histBits F γ L ω j e = mvN (CD.lo e + 1) Hl + (Hl.map fbB).sum :=
    histOps_fbits_eq _ _
  -- the moves
  set W : ℝ := ((qh : ℝ) - ql) + 2 * (par.G * par.a j)
  have hW0 : 0 ≤ W := add_nonneg (sub_nonneg.mpr hqR)
    (mul_nonneg zero_le_two (mul_nonneg hG.le (Nat.cast_nonneg _)))
  have hW : ∀ k < j, wd ql qh (gG par) k ≤ W := fun k hk => by
    unfold wd
    have h1 := gG_le par k
    have h2 : (par.a (k + 1) : ℝ) ≤ par.a j := by
      exact_mod_cast (QPT1PriceCount.strictMono_a par).monotone hk
    have h3 : par.G * (par.a (k + 1) : ℝ) ≤ par.G * par.a j := mul_le_mul_of_nonneg_left h2 hG.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h1.trans h3) zero_le_two)
  have hpos : ∀ r ∈ Hl, ql - (gG par r.k : ℤ) ≤ r.C.lo ∧ r.C.lo ≤ qh + (gG par r.k : ℤ) ∧
      r.k < j := fun r hr => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hfacts r hr
    change r.S.len ≤ gG par r.k at a5
    have := r.C.le
    have := r.S.le
    simp only [PP.Iv.Sub, PP.Iv.Meets, PP.Iv.len] at a2 a3 a4 a5
    refine ⟨?_, ?_, a1⟩ <;> omega
  have hmv := mvN_le ql qh hq (gG par) (gG_mono par) (fun k => 2 ^ M * par.a (k + 1)) M
    (fun k => Nat.le_mul_of_pos_right _ (par.a_pos _)) j W hW0 hW (CD.lo e + 1) le_rfl hq Hl
    (ord_locHist h hf.1 L j e) hpos
  have hM0 : (0 : ℝ) < 2 ^ M := pow_pos zero_lt_two M
  -- the geometric sum
  have hqi0 : 0 ≤ par.qm⁻¹ := inv_nonneg.mpr (zero_le_one.trans hq1.le)
  have hqi1 : par.qm⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hgeo : ∑ k ∈ Finset.range j, 2 * wd ql qh (gG par) k / (par.a (k + 1) : ℕ) ≤
      2 * ((qh : ℝ) - ql) / (1 - par.qm⁻¹) + 4 * par.G * j := by
    have hterm : ∀ k ∈ Finset.range j, 2 * wd ql qh (gG par) k / (par.a (k + 1) : ℕ) ≤
        2 * ((qh : ℝ) - ql) * par.qm⁻¹ ^ k + 4 * par.G := fun k _ => by
      have ha := QPT1PriceCount.a_ge_pow par k
      have hpk : 0 < par.qm ^ k := pow_pos (zero_lt_one.trans hq1) k
      have hapos : (0 : ℝ) < par.a (k + 1) := hpk.trans_le ha
      have e1 : 2 * wd ql qh (gG par) k / (par.a (k + 1) : ℕ) =
          2 * (((qh : ℝ) - ql) / par.a (k + 1)) + 4 * ((gG par k : ℝ) / par.a (k + 1)) := by
        unfold wd; ring
      have e2 : ((qh : ℝ) - ql) / par.a (k + 1) ≤ ((qh : ℝ) - ql) * par.qm⁻¹ ^ k := by
        rw [inv_pow, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hqR) hpk ha
      have e3 : (gG par k : ℝ) / par.a (k + 1) ≤ par.G := by
        rw [div_le_iff₀ hapos]; exact gG_le par k
      rw [e1]; linarith only [e2, e3]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := j) hqi0 hqi1
    rw [← Finset.range_eq_Ico, pow_zero] at hg
    have h2 : 2 * ((qh : ℝ) - ql) * ∑ k ∈ Finset.range j, par.qm⁻¹ ^ k ≤
        2 * ((qh : ℝ) - ql) * (1 / (1 - par.qm⁻¹)) :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg zero_le_two (sub_nonneg.mpr hqR))
    have h3 : 2 * ((qh : ℝ) - ql) * (1 / (1 - par.qm⁻¹)) = 2 * ((qh : ℝ) - ql) / (1 - par.qm⁻¹) := by
      ring
    linarith only [h2, h3]
  have hgeoM : ∑ k ∈ Finset.range j, 2 * wd ql qh (gG par) k / ((2 ^ M * par.a (k + 1) : ℕ) : ℝ) =
      (∑ k ∈ Finset.range j, 2 * wd ql qh (gG par) k / (par.a (k + 1) : ℕ)) / 2 ^ M := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [div_div, mul_comm ((par.a (k + 1) : ℕ) : ℝ)]
  -- the births
  have hrec : ∀ r ∈ Hl, (fbB r : ℝ) + (nbits (2 ^ M * par.a (r.k + 1)) : ℝ) ≤
      ((M : ℝ) + 3 + 5 * par.G) * (par.a (r.k + 1) : ℝ) := fun r hr => by
    obtain ⟨_, a2, a3, _, a5⟩ := hfacts r hr
    have b1 := fbB_le r _ a2 a3 a5
    have b2 := nbits_le_self (par.a (r.k + 1))
    have b3 : r.k + 1 ≤ par.a (r.k + 1) := by
      simpa using (QPT1PriceCount.strictMono_a par).id_le (r.k + 1)
    have b4 := nbits_mul_le (2 ^ M) (par.a (r.k + 1))
    have b5 : nbits (2 ^ M) ≤ M + 1 := nbits_le_of_lt_pow (Nat.pow_lt_pow_succ (by norm_num))
    have c1 : (fbB r : ℝ) ≤ r.k + 5 * (gG par r.k : ℝ) := by exact_mod_cast b1
    have c2 : (nbits (2 ^ M * par.a (r.k + 1)) : ℝ) ≤ M + 1 + par.a (r.k + 1) := by
      exact_mod_cast b4.trans (Nat.add_le_add b5 b2)
    have c3 : (r.k : ℝ) + 1 ≤ par.a (r.k + 1) := by exact_mod_cast b3
    have c4 := gG_le par r.k
    have c5 : ((M : ℝ) + 1) * 1 ≤ ((M : ℝ) + 1) * par.a (r.k + 1) :=
      mul_le_mul_of_nonneg_left (QPT1PriceCount.a_ge_one par _)
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    linarith only [c1, c2, c3, c4, c5]
  have hbirths : ((Hl.map fbB).sum : ℝ) +
      (Hl.map fun r => (nbits (2 ^ M * par.a (r.k + 1)) : ℝ)).sum ≤
      ((M : ℝ) + 3 + 5 * par.G) * (Hl.map fun r => (par.a (r.k + 1) : ℝ)).sum := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_add, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun r hr => hrec r hr
  -- assembly
  have t1 : ((M : ℝ) + 3 + 5 * par.G) * (Hl.map fun r => (par.a (r.k + 1) : ℝ)).sum ≤
      ((M : ℝ) + 3 + 5 * par.G) * (hOf par Cseed * n) :=
    mul_le_mul_of_nonneg_left (hsa.trans hbud)
      (add_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (by norm_num) hG.le))
  have t2 : par.G * par.a j ≤ par.G * n := mul_le_mul_of_nonneg_left haj hG.le
  have hd : 0 < 1 - par.qm⁻¹ := sub_pos.mpr hqi1
  have t3 : 2 * ((qh : ℝ) - ql) / (1 - par.qm⁻¹) ≤ 2 * (Cseed * n) / (1 - par.qm⁻¹) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ zero_le_two) hd.le
  have t4 : par.G * j ≤ par.G * n :=
    mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right zero_le_one) hj) hG.le
  have t5 : (M : ℝ) ≤ M * n := by
    have h1n : (1 : ℝ) ≤ n := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg j)) hj
    simpa using mul_le_mul_of_nonneg_left h1n (Nat.cast_nonneg M)
  have hWdef : W = ((qh : ℝ) - ql) + 2 * (par.G * par.a j) := rfl
  have e5 : 2 * (Cseed * n) / (1 - par.qm⁻¹) = 2 * Cseed / (1 - par.qm⁻¹) * n := by ring
  set X : ℝ := 2 * W + ∑ k ∈ Finset.range j, 2 * wd ql qh (gG par) k / (par.a (k + 1) : ℕ)
  have hX : X ≤ (2 * Cseed + 4 * par.G + 2 * Cseed / (1 - par.qm⁻¹) + 4 * par.G) * n := by
    linarith only [hWdef, hQ, t2, hgeo, t3, t4, e5]
  have hXM : X / 2 ^ M ≤
      (2 * Cseed + 4 * par.G + 2 * Cseed / (1 - par.qm⁻¹) + 4 * par.G) / 2 ^ M * n := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hX hM0.le
  have hXd : X / 2 ^ M = 2 * (W / 2 ^ M) +
      (∑ k ∈ Finset.range j, 2 * wd ql qh (gG par) k / (par.a (k + 1) : ℕ)) / 2 ^ M := by
    simp only [X]; ring
  rw [hsplit, Nat.cast_add]
  unfold hBOf
  have hmv' : (mvN (CD.lo e + 1) Hl : ℝ) ≤
      (Hl.map fun r => (nbits (2 ^ M * par.a (r.k + 1)) : ℝ)).sum + M + 2 * (W / 2 ^ M) +
        ∑ k ∈ Finset.range j, 2 * wd ql qh (gG par) k / ((2 ^ M * par.a (k + 1) : ℕ) : ℝ) := hmv
  rw [hgeoM] at hmv'
  linarith only [hmv', hbirths, t1, t5, hXM, hXd]

end QPBX
