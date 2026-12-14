import imbrie.QULqKg
import imbrie.QULnMeet
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2RL
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QLRun
import imbrie.QPConstExGeom
import imbrie.QPConstExFam
import imbrie.QPConstExRule
import imbrie.QXFinal3

/-! # QULtBox · Type II root locality at QULk's families with gate depth `gdB` (worker QULt)

Round of 2026-12-07 22:25 (extra worker); log `QU_LT_log.md`.

QULn reduced Type II root locality (`QULn.T2LocN`) at QULd's families `KT2`/`KmT2` to six residual fields
(`QULn.T2RunsND`). QULd's families carry no gate margin (QULk's F1, risk M2 of `QU_FINP_log.md`) and their
value boxes are too shallow for the windows (QULi's F2): the Type I chain was rebuilt on QULk's families with
a third, gate family and QULq's gate depth `gdB`. Here the Type II twins:

* §1 the families `KT2`, `KgT2`, `KmT2` (QULk's `KT`, `KgT`, `KmT` on `Qu e`, which is `resBox e`
  verbatim), and the M2 finding in Lean: QULd's `KmT2 (k+1)` lies in NO family with the gate margin
  (`no_gate_family_T2`, QULk's `no_gate_family_QULd` read at Type II);
* §2 the numbers: `dK_mono`, `hWB_F3` (an atom of diameter `≤ 617 a_{t+1}` meeting the principal's
  context of step `j ≥ 1` lies in `K t`, `t ≤ j`; the Type II closure, which unlike Type I's principal
  clause covers the whole context, not only the booking);
* §3 `T2RunsNB` (the residual of `T2LocN` at the new families: the class run's clocks `cls`, the
  diameters `diamF`, `diamC` at `617 a_{k+1}`, RLV's `iv1`, `mid`), and **`t2LocN_of_B`**: every box field
  of `QULn.T2LocN` proved at `F3` for `617 ≤ c_p ≤ 4000`, `r0 ≤ 481` (nesting, guard margin, clock-0 box,
  full-run margin, context closures on both runs, `TestRestN.guard` from QULq's `hB_F3B`, `meet` from
  QULn), and QULn's field `asupC` derived from `cls` (the pass's `val.asup`);
* **`t2_rl_F3B`**: the field `QXFinal3.Remaining3.t2_rl` from `T2RunsNB` through `QULn.t2_rl_N`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QULt

open ImbrieModel PX PX.RS PX.RP QPRun QPT2Cat QPT2RL QPT2Cover QPRLT2 QLRun

/-! ## 1. The families -/

/-- **The Type II family `K`** at gate depth `gd`: QULk's `KT` on `Qu e = resBox e` (independent of the
sample and of the class). -/
def KT2 (r0 : ℕ) (p g gd : ℕ → ℕ) : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L) :=
  fun L _ j e _ k => QULk.KT r0 p g gd L e j k

/-- **The Type II gate family `Kg`** (QULk's `KgT`). -/
def KgT2 (r0 : ℕ) (p g gd : ℕ → ℕ) : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L) :=
  fun L _ j e _ k => QULk.KgT r0 p g gd L e j k

/-- **The Type II family `Km`** (QULk's `KmT`). -/
def KmT2 (r0 : ℕ) (p g gd : ℕ → ℕ) : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L) :=
  fun L _ j e _ k => QULk.KmT r0 p g gd L e j k

section M2
open QPConstEx QXFinal3

/-- **M2 in Lean: QULd's Type II value box `KmT2 (k+1)` lies in no family with the gate margin**, at `F3`,
at every key with `0 ≤ lo e` and room (QULk's `no_gate_family_QULd`: QULd's `KmT2` is QULd's Type I `KmT`
on `Qu e = resBox e`). So the class run's pass `PassC.lg` at QULd's families cannot be obtained by QULf's
gate-margin route; a core of gate below one of a class birth whose box leaves `Qu e` can sit inside
`KmT2 (k+1)` (it may lie up to `gdT (k+1) − 2` sites deep, `dKm (k+1) < gdT (k+1)`). -/
theorem no_gate_family_T2 (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 : ℕ} (hcp : cp ≤ 4000)
    (hr0 : r0 ≤ 481) {L : ℕ} {ω : Disorder} {e : CD.Key} {c : T2Class} (k j : ℕ) (hlo : 0 ≤ CD.lo e)
    (hroom : CD.lo e + 1 + 2 * ((QULd.dKm r0 (QULd.pF cp) (QUGSep.gk parT) (k + 1) : ℕ) : ℤ) ≤ CD.hi e)
    (hL : CD.lo e + 1 + ((QULd.dKm r0 (QULd.pF cp) (QUGSep.gk parT) (k + 1) : ℕ) : ℤ) < L)
    {Kg : ℕ → Finset (Fin L)} (hm : QULfGate.GateMarginF (F3 P q) γ L e Kg) :
    ¬ QULd.KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L ω j e c (k + 1) ⊆ Kg (k + 1) :=
  fun h => QULk.no_gate_family_QULd P q γ hcp hr0 k j hlo hroom hL hm h

end M2

/-! ## 2. The numbers at `F3`, gate depth `gdB` -/

section Num
open QPConstEx

theorem dK_mono (r0 : ℕ) (p g gd : ℕ → ℕ) {k k' : ℕ} (h : k ≤ k') :
    QULk.dK r0 p g gd k ≤ QULk.dK r0 p g gd k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((QULk.dK_le_dKm r0 p g gd _).trans (QULk.dKm_le_dK_succ r0 p g gd _))

variable {cp r0 : ℕ} (ρ0 : ℝ≥0) (ε : ℝ)

/-- At the principal's own clock `j ≥ 1`: `dK j + 617 a_{j+1} ≤ reach_{j+1} + 1`. -/
theorem hWB_at (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    ∀ j, 1 ≤ j → QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) QULq.gdB j + 617 * aT (j + 1) ≤
      reach (bpT ρ0) (PT ε) (j + 1) + 1
  | 0, h => absurd h (by omega)
  | 1, _ => by
    rw [QULq.dK_one_B, QULk.reach_F3, max_eq_right (by omega : r0 ≤ 25161)]
    show 25161 + cp * 40 + 2 * (216 * 40) + 617 * aT 2 ≤ 12358 * QULk.ST 1 + 1
    have e2 : aT 2 = 72 := rfl
    have e1 : QULk.ST 1 = 40 := rfl
    rw [e2, e1]
    omega
  | k + 2, _ => by
    rw [QULq.dK_succ_succ_B hcp hr0 k, QULk.reach_F3]
    have hS : QULk.ST (k + 2) = QULk.ST k + aT (k + 1) + aT (k + 2) := by
      have h1 := QULk.ST_succ (k + 1)
      rw [QULk.ST_succ k] at h1
      exact h1
    rw [hS]
    have h12 : aT (k + 1) ≤ aT (k + 2) := (aT_lt_succ (k + 1)).le
    have h40 : 40 ≤ aT (k + 2) := aT_ge (k + 1)
    have hr : 10 * aT (k + 2 + 1) ≤ 19 * aT (k + 2) := (aT_ratio_nat (k + 2)).2
    have hX : cp * aT (k + 2) ≤ 4000 * aT (k + 2) := Nat.mul_le_mul_right _ hcp
    generalize cp * aT (k + 2) = X at hX ⊢
    omega

/-- **The Type II context closure at `gdB`**: for `1 ≤ j`, `t ≤ j`, `dK t + 617 a_{t+1} ≤ reach_{j+1} + 1`
(the input `hd` of `QULd.win_inner` with diameter `617 a_{t+1}`). -/
theorem hWB_F3 (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (j t : ℕ) (hj : 1 ≤ j) (ht : t ≤ j) :
    QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) QULq.gdB t + 617 * aT (t + 1) ≤
      reach (bpT ρ0) (PT ε) (j + 1) + 1 := by
  have h1 : QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) QULq.gdB t + 617 * aT (t + 1) ≤
      QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) QULq.gdB j + 617 * aT (j + 1) :=
    Nat.add_le_add (dK_mono _ _ _ _ ht) (Nat.mul_le_mul_left _ (aT_strictMono.monotone (by omega)))
  exact h1.trans (hWB_at ρ0 ε hcp hr0 j hj)

end Num

/-! ## 3. The residual at the new families, and the box fields -/

variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-- **`TestRestN.guard` at `KmT2`** from the numeric condition `hB` (QULd's `testRest_of` at QULk's
families). -/
theorem guard_of {r0 : ℕ} {p gd : ℕ → ℕ}
    (hB : ∀ k, QULk.dKm r0 p (QUGSep.gk F.par) gd k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3))
    {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class} {k : ℕ} {qb : PP.Iv × PP.Iv × PP.Iv}
    (hbox : locBox T F γ L (QuC e) (Qu e) c ω k qb ⊆ Qu e) :
    clip L qb.2.2 ⊆ KmT2 r0 p (QUGSep.gk F.par) gd L ω j e c k := by
  have hk : (FC.wPassC T.fp (wpar T F γ (ext (QuC e) ω))
      (frun T F γ L (Qu e) c (ext (QuC e) ω) k)).st.k = k + 1 :=
    QPRLVGate.clock_frun T F γ L _ c _ k
  have hbox' : (I1WRun.boxS F.bp (F.Pr γ (ext (QuC e) ω)) 0 L (k + 1) qb.2.2).sites ⊆ Qu e := by
    unfold locBox at hbox
    rw [hk] at hbox
    exact hbox
  exact (QULd.clip_inner_of_boxS hbox').trans (QULd.inner_anti (hB k))

/-- **The residual of `QULn.T2LocN` at QULk's families with gate depth `gdB`** (`KT2 r0 (pF c_p) (gk) gdB`,
`KmT2 …`), at steps `j ≥ 1` only: the class run's clocks (`cls`), the diameters `617 a_{k+1}` of the atoms
of the full run (`diamF`) and of the class run (`diamC`) at the clocks `k ≤ j`, RLV's (iv) at the clocks
`1 ≤ k ≤ j + 1` (`iv1`) and the mid-pass relation (`mid`). QULn's `asupC` is not a field (it follows from
`cls`). Non-vacuity: `diamF`, `diamC` fail for one atom longer than `617 a_{k+1}`; `cls`, `iv1`, `mid` are
statements on two different runs. -/
structure T2RunsNB (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop where
  cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QULb.CClockGR T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          c.hist
          (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
          (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k
  diamF : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k ≤ j,
        QLPass.AllDiam (617 * QPConstEx.aT (k + 1)) (fullRun T F γ L ω j k).Y
  diamC : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k ≤ j,
        QLPass.AllDiam (617 * QPConstEx.aT (k + 1))
          (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) k).Y
  iv1 : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, 1 ≤ k → k ≤ j + 1 →
        LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
          (QPLR.fZ (wpar T F γ ω) (F.D L) (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j) k)
          (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
            (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
              (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
            I1Geom.reg0 c.hist k)
  mid : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
          (I1JPass.gpassF (wpar T F γ ω).P
            (QPLR.fZ (wpar T F γ ω) (F.D L) (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j) k))
          (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
              (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
              I1Geom.reg0 c.hist k))

section F3
open QPConstEx QXFinal3

/-- **`QULn.T2LocN` at `F3` from `T2RunsNB`** (`617 ≤ c_p ≤ 4000`, `r0 ≤ 481`): every box field proved at
QULk's families with gate depth `gdB`; `asupC` from the pass of `cls`. -/
theorem t2LocN_of_B (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (h : T2RunsNB (T3 P q) (F3 P q) γ r0 cp) :
    QULn.T2LocN (T3 P q) (F3 P q) γ := by
  refine ⟨KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB,
    KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB, ?_, ?_, ?_⟩
  · refine QULn.T2RunsN.of_box0
      (fun L ω j i t hj hf c hc =>
        ⟨fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k, fun k => QULk.KT_succ_sub_KmT _ _ _ _ L _ j k,
          h.cls L ω j i t hj hf c hc⟩)
      (fun L ω j i t hj hf c hc k hk => ?_)
      (fun L ω j i t _ _ c _ x hx => QULk.KT_mem _ _ _ _ L _ j hx)
      h.iv1 h.mid
      (fun L ω j i t _ _ c _ k _ => QULk.margin _ _ _ _ L _ j k)
    have hd := h.diamF L ω j i t hj hf c hc k (Nat.lt_succ_iff.1 hk)
    have hm : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
    exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
      QULk.pass _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega)))
  · refine ⟨fun L ω j i t hj hf c hc s hs a => ?_, fun L ω j i t hj hf c hc s hs a ha => ?_,
      fun L ω j i t hj hf c hc s hs a ha => ?_⟩
    · exact QLPass.supp_mono ((h.cls L ω j i t hj hf c hc s (Nat.lt_succ_of_le hs)).pass.val.asup a)
        Finset.subset_union_left
    · have hr : RowOK (F3 P q) γ L ω j i
          ⟨s, ctxG ((F3 P q).Pr γ ω) ((F3 P q).runAt γ ω L j).2 (St (F3 P q) γ ω L j) i, ∅, ∅⟩ :=
        ⟨hs, le_rfl, le_rfl⟩
      exact QULd.win_inner hr (h.diamF L ω j i t hj hf c hc s hs)
        (hWB_F3 P.densityBound (epsOf γ) hcp' hr0 j s hj hs) ha
    · have hr : RowOK (F3 P q) γ L ω j i
          ⟨s, ctxG ((F3 P q).Pr γ ω) ((F3 P q).runAt γ ω L j).2 (St (F3 P q) γ ω L j) i, ∅, ∅⟩ :=
        ⟨hs, le_rfl, le_rfl⟩
      exact QULd.win_inner hr (h.diamC L ω j i t hj hf c hc s hs)
        (hWB_F3 P.densityBound (epsOf γ) hcp' hr0 j s hj hs) ha
  · have hB : ∀ k, QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB k ≤
        (F3 P q).bp.Kcmp * ((F3 P q).P γ).a (k + 1) + (reach (F3 P q).bp ((F3 P q).P γ) (k + 1) +
          (F3 P q).bp.Cinv * ((F3 P q).P γ).a (k + 1) + 3) :=
      QULq.hB_F3B P.densityBound (epsOf γ) hcp' hr0
    exact ⟨fun L ω j i t _ hf c hc k qb hq _ => QULn.meet_F3 P q hγ L ω j i t hf c hc k qb hq,
      fun L ω j i t _ hf c hc k qb hq hbox =>
        guard_of (T := T3 P q) (F := F3 P q) (γ := γ) (r0 := r0) (p := QULd.pF cp) (gd := QULq.gdB)
          hB hbox⟩

/-- **The field `QXFinal3.Remaining3.t2_rl` from `T2RunsNB`** on the range (through `QULn.t2_rl_N`). -/
theorem t2_rl_F3B (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (h : ∀ γ, (F3 P q).InRange γ → T2RunsNB (T3 P q) (F3 P q) γ r0 cp) :
    ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ :=
  fun γ hγ => QULn.t2_rl_N P q γ hγ (t2LocN_of_B P q hγ hcp hcp' hr0 (h γ hγ))

end F3

end QULt

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULt
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX.RP QPT2Cover QPRLT2 QPConstEx QXFinal3

theorem t2LocN_of_Bg (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (h : T2RunsNB (T3g Crec P q) (F3g Crec P q) γ r0 cp) :
    QULn.T2LocN (T3g Crec P q) (F3g Crec P q) γ := by
  refine ⟨KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB,
    KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB, ?_, ?_, ?_⟩
  · refine QULn.T2RunsN.of_box0
      (fun L ω j i t hj hf c hc =>
        ⟨fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k, fun k => QULk.KT_succ_sub_KmT _ _ _ _ L _ j k,
          h.cls L ω j i t hj hf c hc⟩)
      (fun L ω j i t hj hf c hc k hk => ?_)
      (fun L ω j i t _ _ c _ x hx => QULk.KT_mem _ _ _ _ L _ j hx)
      h.iv1 h.mid
      (fun L ω j i t _ _ c _ k _ => QULk.margin _ _ _ _ L _ j k)
    have hd := h.diamF L ω j i t hj hf c hc k (Nat.lt_succ_iff.1 hk)
    have hm : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
    exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
      QULk.pass _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega)))
  · refine ⟨fun L ω j i t hj hf c hc s hs a => ?_, fun L ω j i t hj hf c hc s hs a ha => ?_,
      fun L ω j i t hj hf c hc s hs a ha => ?_⟩
    · exact QLPass.supp_mono ((h.cls L ω j i t hj hf c hc s (Nat.lt_succ_of_le hs)).pass.val.asup a)
        Finset.subset_union_left
    · have hr : RowOK (F3g Crec P q) γ L ω j i
          ⟨s, ctxG ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).runAt γ ω L j).2 (St (F3g Crec P q) γ ω L j) i, ∅, ∅⟩ :=
        ⟨hs, le_rfl, le_rfl⟩
      exact QULd.win_inner hr (h.diamF L ω j i t hj hf c hc s hs)
        (hWB_F3 P.densityBound (epsOf γ) hcp' hr0 j s hj hs) ha
    · have hr : RowOK (F3g Crec P q) γ L ω j i
          ⟨s, ctxG ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).runAt γ ω L j).2 (St (F3g Crec P q) γ ω L j) i, ∅, ∅⟩ :=
        ⟨hs, le_rfl, le_rfl⟩
      exact QULd.win_inner hr (h.diamC L ω j i t hj hf c hc s hs)
        (hWB_F3 P.densityBound (epsOf γ) hcp' hr0 j s hj hs) ha
  · have hB : ∀ k, QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB k ≤
        (F3g Crec P q).bp.Kcmp * ((F3g Crec P q).P γ).a (k + 1) + (reach (F3g Crec P q).bp ((F3g Crec P q).P γ) (k + 1) +
          (F3g Crec P q).bp.Cinv * ((F3g Crec P q).P γ).a (k + 1) + 3) :=
      QULq.hB_F3B P.densityBound (epsOf γ) hcp' hr0
    exact ⟨fun L ω j i t _ hf c hc k qb hq _ => QULn.meet_F3g P q hγ L ω j i t hf c hc k qb hq,
      fun L ω j i t _ hf c hc k qb hq hbox =>
        guard_of (T := (T3g Crec) P q) (F := (F3g Crec) P q) (γ := γ) (r0 := r0) (p := QULd.pF cp) (gd := QULq.gdB)
          hB hbox⟩

end QULt
