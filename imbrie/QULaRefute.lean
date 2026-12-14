import imbrie.QULaMech
import imbrie.QUGSepT2
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2

/-! # QULaRefute · `T1Runs`, `T1Loc`, `T2Runs`, `T2Loc` and RLV's `hst` are false at every witness of
the stated shape (worker QULa)

Round of 2026-12-07 19:00, item 3 (root locality), defect F0 of `QU_GSEP_log.md`. Log `QU_LA_log.md`.

**Type I** (`not_t1Runs_of_wit`, `not_t1Loc_of_wit`, and the variants of `QUGSep`: `not_t1RunsG_of_wit`,
`not_t1RunsW_of_wit`, `not_t1LocG_of_wit`, `not_t1LocW_of_wit`). At a row witness
`RowWit F par' γ L e r ω H μ j` with
* prefix depth `K (F.P γ) = a_1 − 1 ≥ 2`,
* `1 ≤ lo e`, `lo e + 1 < L`, `lo e + 1 ≤ hi e` (a nonempty `Q` inside `Λ`, collar site not `0`),
* the witness's mask SOFT at the collar site: `μ (lo e) = false`,
* a record `β ∈ H` of clock `0` with `β.B.lo = lo e + 1`,

`QPLR.T1Runs F par' γ K Km` is false for EVERY box family `K`, `Km`: its field `l` asks `GuardSep` at
clock 0 of the local run, and `GuardSep.asg` fails at `β` (`QULaMech`). Hence `QPLR.T1Loc F par' γ` is
false. No other condition: `GuardSep` reads no box, the clock-0 state of the local run reads no birth.

**RLV** (`not_hst_rlv_of_wit`): at such a witness, RLV's step hypothesis `StepSt2` at clock 0 between
the two FORMAL runs (witness data / local data, the `hst` of `QPRLV2.runVal2`, `midVal2`,
`rl_values2`, `QPLR.formal_of_rlv`) is false for every pair of parameters, registers and boxes
(its `gs'` fails on the local formal state `gpassF` of the start).

**Type II** (`not_t2Runs_of`, `not_t2Loc_of`, `not_t2RunsG_of`, `not_t2LocG_of`). At an actual capped
shell with a class `c` of local data (`LocData`), key `e`, if the full history `rHY … j` has a record
`β` of clock `0` with `β.B.lo = lo e + 1`, `lo e ≤ β.S.lo` and `β.S` meeting `QIv e` (so `β` is in
the class's history), with `1 ≤ lo e`, `lo e + 1 < L` and prefix depth `≥ 2`, then `QPLR.T2Runs` (and
`T2Loc`) is false: the class run starts at `maskFn (Qu e) c`, hard at `lo e`.
(The condition `lo e ≤ β.S.lo` is stated directly: the full history's guards come from the rule's
own guard oracle, `QPBX.adm_rHY`, not from `GF.gC`, so `QULa.witness_guard_lo` is not applied there.)
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULa

open MBL ImbrieModel PX PX.PW PX.RS PX.FH I1WRun QPRun
open QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. Type I -/

section T1
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- The collar site `lo e` as a site of `Λ`. -/
def colSite (e : CD.Key) (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) : Fin L :=
  ⟨(CD.lo e).toNat, by omega⟩

theorem colSite_val (e : CD.Key) (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) :
    ((colSite e h1 hL).val : ℤ) = CD.lo e := by
  show (((CD.lo e).toNat : ℕ) : ℤ) = CD.lo e
  omega

/-- **The clock-0 birth of the witness is a birth of clock 0 of the local history.** -/
theorem trip_mem_decH (hW : RowWit F par' γ L e r ω H μ j) {β : BirthRec} (hβ : β ∈ H)
    (hk : β.k = 0) (hB : β.B.lo = CD.lo e + 1) (hQ : CD.lo e + 1 ≤ CD.hi e) :
    (β.C, β.B, β.S) ∈ (decH r.1).trips 0 := by
  have hBS := (hW.2.1.recs β hβ).BS
  have hle := β.B.le
  have hm : β ∈ decH r.1 := by
    refine (QUGSep.mem_loc hW).2 ⟨hβ, ?_, by omega⟩
    show β.S.lo ≤ CD.hi e ∧ min (CD.lo e + 1) (CD.hi e) ≤ β.S.hi
    obtain ⟨h1, h2⟩ := hBS
    constructor
    · omega
    · have := min_le_left (CD.lo e + 1) (CD.hi e)
      omega
  have := QPLR.trips_of_mem hm
  rwa [hk] at this

/-- The data of a failing witness, unpacked: the collar site, the local mask hard there, the birth in
the local history, the bounds on `B` and the witness's guard. -/
theorem failing_data (hW : RowWit F par' γ L e r ω H μ j) (h1 : 1 ≤ CD.lo e)
    (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e) (hsoft : μ (CD.lo e) = false)
    {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0) (hB : β.B.lo = CD.lo e + 1) :
    maskL e r (0 + ((colSite e h1 hL).val : ℤ)) = true ∧
      (β.C, β.B, β.S) ∈ (decH r.1).trips 0 ∧
      β.B.lo ≤ ((colSite e h1 hL).val : ℤ) + 1 ∧ ((colSite e h1 hL).val : ℤ) + 1 ≤ β.B.hi ∧
      ((colSite e h1 hL).val : ℤ) ≤ β.S.lo := by
  have hv := colSite_val e h1 hL
  have hle := β.B.le
  have hBΛ : (clip L β.B).Nonempty := by
    refine ⟨⟨(CD.lo e + 1).toNat, by omega⟩, ?_⟩
    rw [mem_clip]
    show β.B.lo ≤ (((CD.lo e + 1).toNat : ℕ) : ℤ) ∧ (((CD.lo e + 1).toNat : ℕ) : ℤ) ≤ β.B.hi
    omega
  have hS := witness_guard_lo hW.2.1 (x := CD.lo e) (by rw [zero_add]; exact hsoft) hβ hk hB hBΛ
  refine ⟨by rw [hv, zero_add]; exact maskL_lo e r, trip_mem_decH hW hβ hk hB hQ, by omega, by omega,
    by omega⟩

/-- **`QPLR.T1Runs` is false at a failing row witness**, for every box family. -/
theorem not_t1Runs_of_wit {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}
    (hW : RowWit F par' γ L e r ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ)) (h1 : 1 ≤ CD.lo e)
    (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e) (hsoft : μ (CD.lo e) = false)
    {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0) (hB : β.B.lo = CD.lo e + 1) :
    ¬ QPLR.T1Runs F par' γ K Km := by
  intro h
  obtain ⟨hx, hm, hB1, hB2, hS⟩ := failing_data hW h1 hL hQ hsoft hβ hk hB
  have hc := (h.l L e r ω H μ j hW).clock 0 (Nat.succ_pos j)
  exact not_guardSep_wPass0 (P0 := F.Pr γ (QPLR.wL e ω)) _ _ _ _ _ _ _ hK hx
    (by have := colSite_val e h1 hL; omega) (by have := colSite_val e h1 hL; omega) hm hB1 hB2 hS _
    hc.step.gs

/-- **`QPLR.T1Loc` is false at a failing row witness.** -/
theorem not_t1Loc_of_wit (hW : RowWit F par' γ L e r ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) : ¬ QPLR.T1Loc F par' γ := by
  rintro ⟨K, Km, hr, -, -⟩
  exact not_t1Runs_of_wit hW hK h1 hL hQ hsoft hβ hk hB hr

/-- **`QUGSep.T1RunsG` is false at a failing row witness** (its field `l` keeps `StepRest`, whose
`st.asg` is `GuardSep.asg` on the local completed state). -/
theorem not_t1RunsG_of_wit {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}
    (hW : RowWit F par' γ L e r ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ)) (h1 : 1 ≤ CD.lo e)
    (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e) (hsoft : μ (CD.lo e) = false)
    {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0) (hB : β.B.lo = CD.lo e + 1) :
    ¬ QUGSep.T1RunsG F par' γ K Km := by
  intro h
  obtain ⟨hx, hm, hB1, hB2, hS⟩ := failing_data hW h1 hL hQ hsoft hβ hk hB
  have hc := (h.l L e r ω H μ j hW).clock 0 (Nat.succ_pos j)
  exact not_asgIn_wPass0 (P0 := F.Pr γ (QPLR.wL e ω)) _ _ _ _ _ _ _ hK hx
    (by have := colSite_val e h1 hL; omega) (by have := colSite_val e h1 hL; omega) hB1 hB2 hS
    (hc.rest.st.asg _ hm (clip_nonempty_of (by have := colSite_val e h1 hL; omega) hB1 hB2))

theorem not_t1RunsW_of_wit {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}
    (hW : RowWit F par' γ L e r ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ)) (h1 : 1 ≤ CD.lo e)
    (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e) (hsoft : μ (CD.lo e) = false)
    {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0) (hB : β.B.lo = CD.lo e + 1) :
    ¬ QUGSep.T1RunsW F par' γ K Km := by
  intro h
  obtain ⟨hx, hm, hB1, hB2, hS⟩ := failing_data hW h1 hL hQ hsoft hβ hk hB
  have hc := (h.l L e r ω H μ j hW).clock 0 (Nat.succ_pos j)
  exact not_asgIn_wPass0 (P0 := F.Pr γ (QPLR.wL e ω)) _ _ _ _ _ _ _ hK hx
    (by have := colSite_val e h1 hL; omega) (by have := colSite_val e h1 hL; omega) hB1 hB2 hS
    (hc.rest.st.asg _ hm (clip_nonempty_of (by have := colSite_val e h1 hL; omega) hB1 hB2))

theorem not_t1LocG_of_wit (hW : RowWit F par' γ L e r ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) : ¬ QUGSep.T1LocG F par' γ := by
  rintro ⟨K, Km, hr, -, -⟩
  exact not_t1RunsG_of_wit hW hK h1 hL hQ hsoft hβ hk hB hr

theorem not_t1LocW_of_wit (hW : RowWit F par' γ L e r ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) : ¬ QUGSep.T1LocW F par' γ := by
  rintro ⟨K, Km, hr, -, -⟩
  exact not_t1RunsW_of_wit hW hK h1 hL hQ hsoft hβ hk hB hr

/-- **RLV's step hypothesis at clock 0 between the two formal runs is false at a failing witness**
(the `hst` of `QPRLV2.runVal2`/`midVal2`/`rl_values2` and of `QPLR.formal_of_rlv`, for the pair
witness data / local data), for all parameters, registers and boxes: its `gs'` is `GuardSep` on the
local formal state `gpassF` of the start. So `T1Runs.iv`, `.mid` cannot be produced by RLV there. -/
theorem not_hst_rlv_of_wit (hW : RowWit F par' γ L e r ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) (P P' : Params) (x x' : CC) (K Kv : Finset (Fin L)) :
    ¬ QPRLV2.StepSt2 P P'
      (I1JPass.gpassF P (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H 0))
      (I1JPass.gpassF P' (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r)
        (QPLR.wL e ω) 0 (F.plus L) (decH r.1) 0))
      (H.trips 0) ((decH r.1).trips 0) x x' K Kv := by
  intro hst
  obtain ⟨hx, hm, hB1, hB2, hS⟩ := failing_data hW h1 hL hQ hsoft hβ hk hB
  exact not_guardSep_gpass0 (P0 := F.Pr γ (QPLR.wL e ω)) (ω0 := QPLR.wL e ω) (n := F.n γ)
    (plus := F.plus L) P' hK hx (by have := colSite_val e h1 hL; omega)
    (by have := colSite_val e h1 hL; omega) hm hB1 hB2 hS P' x' hst.gs'

end T1

/-! ## 2. Type II -/

section Two

/-- **`TwoRuns` is false** when its second run starts at the canonical start at a mask hard at `x`
(prefix depth `≥ 2`) and its history has a clock-0 birth with `B.lo ≤ x + 1 ≤ B.hi`, `x ≤ S.lo`
(horizon `N ≥ 1`): `c'.clock 0` asks `GuardSep` at clock 0 of that run. -/
theorem not_twoRuns {par : I1FRun.Params} {W W' : WPar} {D : Diag L} {ω ω' : Disorder} {o : ℤ}
    {Y0 : GState L} {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool} {ω0 : Disorder}
    {plus : Config L} {H H' : I1Hist.Hist} {K Km : ℕ → Finset (Fin L)} {N : ℕ} (hN : 0 < N)
    (hK : 2 ≤ PX.SB.K P0) {x : Fin L} (hx : μ (o + (x.val : ℤ)) = true) (hx1 : 1 ≤ x.val)
    (hxL : x.val + 1 < L) {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ PX.FH.Hist.trips H' 0)
    (hB1 : c.2.1.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ c.2.1.hi)
    (hS : (x.val : ℤ) ≤ c.2.2.lo) :
    ¬ QPLR.TwoRuns par W W' D ω ω' o Y0 (FC.fstartY P0 n μ ω0 o L plus) H H' K Km N :=
  fun h => not_guardSep_wPass0 par W' D ω' I1Geom.reg0 H' W'.P hK hx hx1 hxL hc hB1 hB2 hS _
    (h.c'.clock 0 hN).step.gs

/-- **`QUGSep.TwoRunsG` is false** under the same conditions (`c'.clock 0`'s `StepRest`). -/
theorem not_twoRunsG {par : I1FRun.Params} {W W' : WPar} {D : Diag L} {ω ω' : Disorder} {o : ℤ}
    {Y0 : GState L} {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool} {ω0 : Disorder}
    {plus : Config L} {H H' : I1Hist.Hist} {K Km : ℕ → Finset (Fin L)} {N : ℕ} (hN : 0 < N)
    (hK : 2 ≤ PX.SB.K P0) {x : Fin L} (hx : μ (o + (x.val : ℤ)) = true) (hx1 : 1 ≤ x.val)
    (hxL : x.val + 1 < L) {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ PX.FH.Hist.trips H' 0)
    (hB1 : c.2.1.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ c.2.1.hi)
    (hS : (x.val : ℤ) ≤ c.2.2.lo) :
    ¬ QUGSep.TwoRunsG par W W' D ω ω' o Y0 (FC.fstartY P0 n μ ω0 o L plus) H H' K Km N :=
  fun h => not_asgIn_wPass0 par W' D ω' I1Geom.reg0 H' W'.P hK hx hx1 hxL hB1 hB2 hS
    ((h.c'.clock 0 hN).rest.st.asg c hc (clip_nonempty_of hxL hB1 hB2))

end Two

section T2
open QPT2Cat QPT2Cover QPT2Code QPRLT2

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ}
  {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {c : T2Class}

/-- The clock-0 birth of the full history lies in the class's history (`LocData`: the restriction of
the full history to `QIv e`). -/
theorem trip_mem_class (hc : LocData F γ L ω j (key F γ ω L j i) c) {β : BirthRec}
    (hβ : β ∈ FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) (hk : β.k = 0)
    (hSQ : β.S.Meets (QIv (key F γ ω L j i))) : (β.C, β.B, β.S) ∈ PX.FH.Hist.trips c.hist 0 := by
  have hm : β ∈ c.hist := by
    rw [hc.1]
    show β ∈ (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j).filter
      (fun r => decide (r.S.Meets (QIv (key F γ ω L j i))))
    exact List.mem_filter.2 ⟨hβ, decide_eq_true hSQ⟩
  have := QPLR.trips_of_mem hm
  rwa [hk] at this

/-- **`QPLR.T2Runs` is false** at a capped shell with a class of local data whose key has a clock-0
birth of the full history at `B.lo = lo e + 1` with guard starting at `≥ lo e`. -/
theorem not_t2Runs_of {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (hf : CapFail F γ L ω j i t) (hc : LocData F γ L ω j (key F γ ω L j i) c)
    (hK : 2 ≤ PX.SB.K (F.P γ)) (h1 : 1 ≤ CD.lo (key F γ ω L j i))
    (hL : CD.lo (key F γ ω L j i) + 1 < L) {β : BirthRec}
    (hβ : β ∈ FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo (key F γ ω L j i) + 1) (hS : CD.lo (key F γ ω L j i) ≤ β.S.lo)
    (hSQ : β.S.Meets (QIv (key F γ ω L j i))) : ¬ QPLR.T2Runs T F γ K Km := by
  intro h
  have hv := colSite_val (L := L) (key F γ ω L j i) h1 hL
  have hle := β.B.le
  have hK' : 2 ≤ PX.SB.K (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P := hK
  have hx : maskFn (Qu (key F γ ω L j i)) c (0 + ((colSite (L := L) (key F γ ω L j i) h1 hL).val : ℤ))
      = true := by
    rw [hv, zero_add]; exact maskFn_lo _ c
  exact not_twoRuns (Nat.succ_pos j) hK' hx (by omega) (by omega) (trip_mem_class hc hβ hk hSQ)
    (by show β.B.lo ≤ _; omega) (by show _ ≤ β.B.hi; omega) (by show _ ≤ β.S.lo; omega)
    (h.two L ω j i t hf c hc)

theorem not_t2Loc_of (hf : CapFail F γ L ω j i t) (hc : LocData F γ L ω j (key F γ ω L j i) c)
    (hK : 2 ≤ PX.SB.K (F.P γ)) (h1 : 1 ≤ CD.lo (key F γ ω L j i))
    (hL : CD.lo (key F γ ω L j i) + 1 < L) {β : BirthRec}
    (hβ : β ∈ FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo (key F γ ω L j i) + 1) (hS : CD.lo (key F γ ω L j i) ≤ β.S.lo)
    (hSQ : β.S.Meets (QIv (key F γ ω L j i))) : ¬ QPLR.T2Loc T F γ := by
  rintro ⟨K, Km, hr, -, -⟩
  exact not_t2Runs_of hf hc hK h1 hL hβ hk hB hS hSQ hr

/-- **`QUGSep.T2RunsG` is false** under the same conditions. -/
theorem not_t2RunsG_of {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (hf : CapFail F γ L ω j i t) (hc : LocData F γ L ω j (key F γ ω L j i) c)
    (hK : 2 ≤ PX.SB.K (F.P γ)) (h1 : 1 ≤ CD.lo (key F γ ω L j i))
    (hL : CD.lo (key F γ ω L j i) + 1 < L) {β : BirthRec}
    (hβ : β ∈ FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo (key F γ ω L j i) + 1) (hS : CD.lo (key F γ ω L j i) ≤ β.S.lo)
    (hSQ : β.S.Meets (QIv (key F γ ω L j i))) : ¬ QUGSep.T2RunsG T F γ K Km := by
  intro h
  have hv := colSite_val (L := L) (key F γ ω L j i) h1 hL
  have hle := β.B.le
  have hK' : 2 ≤ PX.SB.K (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P := hK
  have hx : maskFn (Qu (key F γ ω L j i)) c (0 + ((colSite (L := L) (key F γ ω L j i) h1 hL).val : ℤ))
      = true := by
    rw [hv, zero_add]; exact maskFn_lo _ c
  exact not_twoRunsG (Nat.succ_pos j) hK' hx (by omega) (by omega) (trip_mem_class hc hβ hk hSQ)
    (by show β.B.lo ≤ _; omega) (by show _ ≤ β.B.hi; omega) (by show _ ≤ β.S.lo; omega)
    (h.two L ω j i t hf c hc)

theorem not_t2LocG_of (hf : CapFail F γ L ω j i t) (hc : LocData F γ L ω j (key F γ ω L j i) c)
    (hK : 2 ≤ PX.SB.K (F.P γ)) (h1 : 1 ≤ CD.lo (key F γ ω L j i))
    (hL : CD.lo (key F γ ω L j i) + 1 < L) {β : BirthRec}
    (hβ : β ∈ FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo (key F γ ω L j i) + 1) (hS : CD.lo (key F γ ω L j i) ≤ β.S.lo)
    (hSQ : β.S.Meets (QIv (key F γ ω L j i))) : ¬ QUGSep.T2LocG T F γ := by
  rintro ⟨K, Km, hr, -, -⟩
  exact not_t2RunsG_of hf hc hK h1 hL hβ hk hB hS hSQ hr

end T2

end QULa
