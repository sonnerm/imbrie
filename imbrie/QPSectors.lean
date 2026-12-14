import imbrie.QPRun
import imbrie.QPEvents
import imbrie.QPOneKey

/-! # QPSectors · the readout in its three sectors

Round QA (2026-12-07), designer DP. Design: `QP_design.md` §3 (readout ladder R1–R4).

`MachineReadout.readout` is asked for every `L, i, m, ω` with `m < R L i ω`. For `γ` in the basic
range, `R = capR` and the samples fall into three sectors (`CP2_Register_Readout.md` §§8–9,
`CP2_MachineReadout.md` §5, RS 3.c.4, MR Lemma M2):

1. **outside the unit box** (`readout_nonunit`): `R = L`; a block `z` outside `[−1, 1]` makes the
   singleton key `(a k, z, z)` occur through its null member at every stage `k`; Lemma K
   (`QPOneKey`) at a stage with `a (k+1) ≥ L + |z − i|` gives the readout. **Proved.**
2. **unit box, entirely soft** (`readout_soft`): the full-volume mask key `(a (k+1), Λ)` at the least
   `k` with `a (k+1) ≥ L` is admissible (`a (k+1) ≤ a_0 L` since `q_+ ≤ a_0`) and occurs; Lemma K at
   stage `k + 1` with `x = i`. No register, no cover, no Type I/II. **Proved.**
3. **unit box with a hard site** (`readout_reach`): given that the closed register after every step
   compiles to a reachable machine state (Theorem R with the cover, `QPLadder.Compile`), and the
   register invariants `WFReg`, `OCoh` along the run, the readout holds with `K = G`: under `Conv` a
   cell through `i` of radius `> m` is the guard of a core `P` with `|S_P| ≤ G t_P` (K2, K3), whose
   root (itself, or the waiting object hiding it, of mass `> a_j ≥ t_P` by (W), K5) contains a point
   of `P` at distance `≤ G t_P`; without `Conv` a live nonzero origin of grade `≤ N` survives to a
   step `j ≥ L`, and the waiting object owning it (O) has mass `> a_j ≥ L`. **Proved** (the inputs
   are the hypotheses named).

Constants used: `M.a = par.a = (P γ).a` (machine stage = PX clock), `1 ≤ G` (`K := G`),
`M.qp ≤ M.a 1` (`q_+ ≤ a_0`, RS 1.1 step 4). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX.RS QPRun QPEvents

namespace QPSectors

/-- The conclusion of `MachineReadout.readout` at one `(L, i, m, ω)`. -/
def ReadoutAt (M : CD.Params) (Ev : CD.Key → Set Disorder) (K : ℝ) {L : ℕ} (i : Fin L) (m : ℕ)
    (ω : Disorder) : Prop :=
  ∃ n : ℕ, ∃ x : ℤ, 1 ≤ n ∧ (m : ℝ) < K * n ∧ |((x - (i.val : ℤ) : ℤ) : ℝ)| ≤ K * n ∧
    ω ∈ CD.BigEv M Ev x n

theorem par_strictMono (par : PP.RegParams) : StrictMono par.a := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h1 := par.lo_ratio n
  have h2 : (0 : ℝ) < par.a n := by exact_mod_cast par.a_pos n
  have h3 := par.qm_gt
  have : (par.a n : ℝ) < par.a (n + 1) :=
    lt_of_lt_of_le (lt_mul_of_one_lt_left h2 h3) h1
  exact_mod_cast this

theorem le_a_of_strictMono {a : ℕ → ℕ} (h : StrictMono a) (n : ℕ) : n ≤ a n := h.id_le n

/-- A sample point `x` at distance at most `D` from a site of `Fin L` with `D ≤ n` and `K ≥ 1`. -/
theorem dist_le_of {K : ℝ} (hK : 1 ≤ K) {x : ℤ} {i : ℤ} {n : ℕ} (h : |x - i| ≤ (n : ℤ)) :
    |((x - i : ℤ) : ℝ)| ≤ K * n := by
  have h1 : |((x - i : ℤ) : ℝ)| ≤ (n : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast h
  have h2 : (n : ℝ) ≤ K * n := le_mul_of_one_le_left (Nat.cast_nonneg n) hK
  exact h1.trans h2

/-! ## Sector 1: outside the unit box -/

/-- **Readout off the unit box** (MR Lemma M2; `CP2_Register_Readout.md` §8.1, with the global unit
box): any `K ≥ 1`. -/
theorem readout_nonunit (M : CD.Params) (F : RuleFam) (γ : ℝ) {K : ℝ} (hK : 1 ≤ K) {L : ℕ}
    (i : Fin L) {m : ℕ} (hm : m < L) {ω : Disorder} (hω : ¬ AJGood.UnitBox ω) :
    ReadoutAt M (Ev F γ L) K i m ω := by
  obtain ⟨z, hz⟩ := QPCyl.exists_not_blockUnit hω
  set k := L + (z - (i.val : ℤ)).natAbs with hk
  have hocc : ω ∈ Ev F γ L (M.a k, z, z) :=
    mem_Ev_null F (QPCyl.mem_nullEv_of (by simp [CD.box, CD.lo, CD.hi]) hz)
  have hbig := QPOneKey.one_key_bigEv_singleton M (Ev F γ L) k z hocc
  have hge : k + 1 ≤ M.a (k + 1) := le_a_of_strictMono M.mono (k + 1)
  refine ⟨M.a (k + 1), z, ?_, ?_, ?_, hbig⟩
  · omega
  · have h1 : (m : ℝ) < M.a (k + 1) := by exact_mod_cast (show m < M.a (k + 1) by omega)
    exact h1.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg _) hK)
  · apply dist_le_of hK
    have : (z - (i.val : ℤ)).natAbs ≤ M.a (k + 1) := by omega
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this

/-! ## Sector 2: entirely soft unit volumes -/

/-- The least regular scale `a (k+1) ≥ L` is at most `a_0 L` when `q_+ ≤ a_0` (RS 3.c.4). -/
theorem exists_soft_scale (M : CD.Params) (hq : M.qp ≤ M.a 1) {L : ℕ} (hL : 1 ≤ L) :
    ∃ k, L ≤ M.a (k + 1) ∧ M.a (k + 1) ≤ M.a 1 * L := by
  classical
  have hex : ∃ k, L ≤ M.a (k + 1) := ⟨L, (le_a_of_strictMono M.mono (L + 1)).trans' (by omega)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    exact Nat.le_mul_of_pos_right _ hL
  · obtain ⟨k', hk'⟩ : ∃ k', Nat.find hex = k' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ L ≤ M.a (k' + 1) := Nat.find_min hex (by omega)
    rw [hk']
    have h1 := M.hi_ratio (k' + 1)
    have h2 : (M.a (k' + 1) : ℝ) < L := by exact_mod_cast (not_le.mp hmin)
    have ha0 : (0 : ℝ) < M.a 0 := by exact_mod_cast QPOneKey.one_le_a M 0
    have ha1 : (0 : ℝ) < M.a 1 := by exact_mod_cast QPOneKey.one_le_a M 1
    have h3 : 0 < M.qp := pos_of_mul_pos_left (ha1.trans_le (M.hi_ratio 0)) ha0.le
    have h4 : (M.a (k' + 1 + 1) : ℝ) < M.a 1 * L := by
      have h5 : M.qp * (M.a (k' + 1) : ℝ) < M.qp * L := mul_lt_mul_of_pos_left h2 h3
      have h6 : M.qp * (L : ℝ) ≤ M.a 1 * L := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg L)
      linarith
    have : M.a (k' + 1 + 1) < M.a 1 * L := by exact_mod_cast h4
    omega

/-- **Readout on an entirely soft unit volume** (`CP2_Register_Readout.md` §8.2, RS Lemma S): the
full-volume mask key at the least regular scale `≥ L`; any `K ≥ 1`. -/
theorem readout_soft (M : CD.Params) (F : RuleFam) (γ : ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hMa : ∀ n, M.a n = (F.P γ).a n) (hq : M.qp ≤ M.a 1) {L : ℕ} (i : Fin L) {m : ℕ}
    (hm : m < L) {ω : Disorder} (hsoft : ¬ F.HardIn L ω) : ReadoutAt M (Ev F γ L) K i m ω := by
  have hL : 1 ≤ L := by omega
  obtain ⟨k, hk1, hk2⟩ := exists_soft_scale M hq hL
  set e : CD.Key := (M.a (k + 1), 0, (L : ℤ) - 1) with he
  have hkey : CD.KeyOK M (k + 1) e := by
    refine ⟨rfl, ?_, ?_⟩
    · show (0 : ℤ) ≤ (L : ℤ) - 1; omega
    · show ((((L : ℤ) - 1 - 0 + 1 : ℤ)) : ℝ) ≤ M.d * M.a (k + 1)
      have h1 : ((((L : ℤ) - 1 - 0 + 1 : ℤ)) : ℝ) = L := by push_cast; ring
      rw [h1]
      have h2 : (L : ℝ) ≤ M.a (k + 1) := by exact_mod_cast hk1
      exact h2.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) M.hd)
  have hmask : MaskKey F γ L e := by
    refine ⟨⟨k, by simp [e, CD.scale, hMa]⟩, by simp [e, CD.lo], ?_, ?_, ?_⟩
    · show (L : ℤ) - 1 < L; omega
    · show (0 : ℤ) ≤ (L : ℤ) - 1; omega
    · show ((M.a (k + 1) : ℕ) : ℤ) ≤ ((F.P γ).a 1 : ℤ) * ((L : ℤ) - 1 - 0 + 1)
      rw [← hMa 1]
      have : (M.a (k + 1) : ℤ) ≤ (M.a 1 : ℤ) * L := by exact_mod_cast hk2
      simpa using this
  have hset : ω ∈ QPMembers.maskSet F.bp.τ0 (CD.box e) := by
    intro x hx
    simp only [CD.box, CD.lo, CD.hi, e, Finset.mem_Icc] at hx
    by_contra hc
    exact hsoft ⟨x.toNat, by omega, by rw [Int.toNat_of_nonneg hx.1]; exact not_lt.mp hc⟩
  have hbig := QPOneKey.one_key_bigEv M (Ev F γ L) hkey (mem_Ev_mask F hmask hset)
    (x := (i.val : ℤ)) ⟨by simp [e, CD.lo], by simp only [e, CD.hi]; omega⟩
  have hlt : M.a (k + 1) < M.a (k + 1 + 1) := M.mono (Nat.lt_succ_self _)
  refine ⟨M.a (k + 1 + 1), i.val, ?_, ?_, ?_, hbig⟩
  · omega
  · have h1 : (m : ℝ) < M.a (k + 1 + 1) := by exact_mod_cast (show m < M.a (k + 1 + 1) by omega)
    exact h1.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg _) hK)
  · simp only [sub_self, Int.cast_zero, abs_zero]
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)

/-! ## Sector 3: unit volumes with a hard site, from reachability -/

/-- **Readout from the compiled registers** (`CP2_MachineReadout.md` §5, RS 3.c.4 proof with
`K = G`): on a unit sample, if every closed register of the canonical run compiles to a reachable
machine state and `WFReg`, `OCoh` hold along the run, then the readout holds with `K = G`. -/
theorem readout_reach_with (M : CD.Params) (F : RuleFam) {γ : ℝ} (hγ : F.InRange γ)
    (E : CD.Key → Set Disorder) (hPa : ∀ n, (F.P γ).a n = F.par.a n) (hG : 1 ≤ F.par.G) {L : ℕ} (i : Fin L) {m : ℕ}
    {ω : Disorder} (hu : AJGood.UnitBox ω)
    (hreach : ∀ j, CD.Reachable M (fun e => ω ∈ E e) (j + 1)
      (compile (F.runAt γ ω L j).2))
    (hwf : ∀ j, PP.WFReg F.par j (F.runAt γ ω L j).2)
    (hoc : ∀ j, OCoh (F.runAt γ ω L j).1.geo (F.runAt γ ω L j).2)
    (hm : m < F.R γ L i ω) : ReadoutAt M E F.par.G i m ω := by
  rw [F.R_of_inRange hγ] at hm
  rcases F.lt_capR hm with ⟨-, -, j, hj⟩ | ⟨hnc, hmL⟩
  · -- `Conv`: a cell through `i` of radius `> m` at step `j`
    have hmL : m < L := lt_of_lt_of_le hj (min_le_left _ _)
    have hmr : m < RuleFam.cellRadAt (F.runAt γ ω L j).2 i := lt_of_lt_of_le hj (min_le_right _ _)
    obtain ⟨c, hc, hci1, hci2, hmc⟩ := RuleFam.exists_cell_of_lt hmr
    set Rg := (F.runAt γ ω L j).2 with hRg
    have hW := hwf j
    obtain ⟨P, hP, hPg, -, -⟩ := hW.k2.2 c hc
    obtain ⟨hPsub, hPlen⟩ := hW.k3 P hP
    rw [hPg] at hPsub hPlen
    obtain ⟨j', hj'1, -, hj'⟩ := hW.tag_sched P hP
    have htag : 1 ≤ P.tag := by rw [hj']; exact F.par.a_pos j'
    have hrad := RuleFam.cellRad_lt_len hci1 hci2
    have hlenG : (c.len : ℝ) ≤ F.par.G * P.tag := hPlen
    have hmG : (m : ℝ) < F.par.G * P.tag := by
      have : (m : ℝ) < c.len := by exact_mod_cast hmc.trans hrad
      linarith
    have hPle := P.iv.le
    have hx : |P.iv.lo - (i.val : ℤ)| ≤ (c.len : ℤ) := by
      unfold PP.Iv.len
      have := hPsub.1
      have := hPsub.2
      rw [abs_le]
      constructor <;> omega
    have hdist : |((P.iv.lo - (i.val : ℤ) : ℤ) : ℝ)| ≤ F.par.G * P.tag := by
      have h1 : |((P.iv.lo - (i.val : ℤ) : ℤ) : ℝ)| ≤ (c.len : ℝ) := by
        rw [← Int.cast_abs]; exact_mod_cast hx
      linarith
    -- the root containing a point of `P`
    have hroot : ∃ r ∈ (compile Rg).roots, r.lo ≤ P.iv.lo ∧ P.iv.lo ≤ r.hi ∧
        ((P.tag : ℕ) : ℝ) ≤ (r.mass : ℝ) := by
      cases hh : Rg.hiddenB P with
      | false =>
        refine ⟨coreObj P, coreObj_mem hP hh, le_rfl, hPle, ?_⟩
        rw [coreObj_mass]
        exact_mod_cast le_max_right _ _
      | true =>
        obtain ⟨w, hw, hsub⟩ := List.any_eq_true.mp hh
        simp only [decide_eq_true_eq] at hsub
        refine ⟨waitObj w, waitObj_mem hw, hsub.1, hPle.trans hsub.2, ?_⟩
        rw [waitObj_mass]
        have h1 := hW.w w hw
        have h2 := hW.k5 P hP
        exact_mod_cast (h2.trans h1.le)
    obtain ⟨r, hr, hr1, hr2, hr3⟩ := hroot
    exact ⟨P.tag, P.iv.lo, htag, hmG, hdist, j + 1, _, hreach j, r, hr, hr1, hr2, hr3⟩
  · -- not `Conv`: an unretired nonzero origin
    have hnconv : ¬ F.Conv γ ω L := fun h => hnc ⟨hu, h⟩
    unfold RuleFam.Conv at hnconv
    push Not at hnconv
    obtain ⟨N, hN⟩ := hnconv
    have hmono := par_strictMono F.par
    set j := N + L with hjdef
    have hNj : N < (F.P γ).a (j + 1) := by
      rw [hPa]; have := le_a_of_strictMono hmono (j + 1); omega
    have hcl := hN j hNj
    unfold RuleFam.Cleared at hcl
    push Not at hcl
    obtain ⟨o', hlive, hnz, -⟩ := hcl
    have hW := hwf j
    obtain ⟨hne, e, he, hel, henz, hI⟩ := hoc j o' hlive hnz
    obtain ⟨y, hy⟩ := hne
    rw [hI, mem_clip] at hy
    obtain ⟨w, hw, hsub⟩ := hW.o e he hel henz
    have hmass := hW.w w hw
    have hjL : L ≤ F.par.a j := (le_a_of_strictMono hmono j).trans' (by omega)
    have hy' := y.isLt
    refine ⟨F.par.a j, y.val, F.par.a_pos j, ?_, ?_, j + 1, _, hreach j, waitObj w,
      waitObj_mem hw, hsub.1.trans hy.1, hy.2.trans hsub.2, ?_⟩
    · have h1 : (m : ℝ) < F.par.a j := by exact_mod_cast (show m < F.par.a j by omega)
      exact h1.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg _) hG)
    · apply dist_le_of hG
      have hi' := i.isLt
      rw [abs_le]
      constructor <;> omega
    · rw [waitObj_mass]
      exact_mod_cast hmass.le

/-- The canonical event-family instance of the event-independent reachability readout. -/
theorem readout_reach (M : CD.Params) (F : RuleFam) {γ : ℝ} (hγ : F.InRange γ)
    (hPa : ∀ n, (F.P γ).a n = F.par.a n) (hG : 1 ≤ F.par.G) {L : ℕ} (i : Fin L) {m : ℕ}
    {ω : Disorder} (hu : AJGood.UnitBox ω)
    (hreach : ∀ j, CD.Reachable M (fun e => ω ∈ Ev F γ L e) (j + 1)
      (compile (F.runAt γ ω L j).2))
    (hwf : ∀ j, PP.WFReg F.par j (F.runAt γ ω L j).2)
    (hoc : ∀ j, OCoh (F.runAt γ ω L j).1.geo (F.runAt γ ω L j).2)
    (hm : m < F.R γ L i ω) : ReadoutAt M (Ev F γ L) F.par.G i m ω :=
  readout_reach_with M F hγ (Ev F γ L) hPa hG i hu hreach hwf hoc hm

end QPSectors
