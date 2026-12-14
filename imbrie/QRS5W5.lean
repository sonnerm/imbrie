import imbrie.QRRT
import imbrie.QRS5OW4
import imbrie.QRS5VPassL
import imbrie.I1OpRun
import imbrie.I1RLDefs
import imbrie.I1WRun
import imbrie.QLRun
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRS5Run
import imbrie.QRS5Step
import imbrie.QRS5Zone
import imbrie.QUGCbStmt
import imbrie.QUGCeRun
import imbrie.QUGCeZone
import imbrie.QUO2aRun
import imbrie.QUZcRun
import imbrie.QUZfDefs

/-! # QRS5W5 · W5 of S5: `hg` of `ringFrz` by a horizon induction; the width of the items at the pass state

Round of 2026-12-09, item S5 (W5 of `QRS5O_workorder.md`, with the truth question of `PairIn.asg`), prefix
`QRS5W5`. Work order `imbrie/QRS5W5_workorder.md`; log `imbrie/QR_S5W5_log.md`.

**W5 (gate one at the record closures of the `ringFrz` run).** A core of the `ringFrz` register at clock `k`
meeting the closure of a record booked in `Kz (k+1)` is the `B` of a TESTED birth `q` of a clock `j < k`
whose guard lies in `Kz (j+1)` (W4's geometry, any provider: `recClos_sub_Kz`, `QRS5O.w4_link`,
`tested_of_meets_Kz`), and its gate is `birthGate` at the `ringFrz` pass state of clock `j`. That gate is one
as soon as the birth matrix of `q` at the `ringFrz` pass state equals the one at the own pass state (where
`Dr''` tests the gap: `gapOK_of_tested`): `gapOK_congr`, `hgAt_of_birthOp`. The equality is the zone
locality of the pair (own, `ringFrz`) at clock `j`, which needs `hg` of `ringFrz` at the clocks `≤ j < k`
only: strong induction on `k` (`hgFrz_of_birthOpN`).

* `ZoneInTRN`, **`runTZ_of_zoneN`**, **`birthOp_eqN`**: QRS5's `ZoneInTR`/`runTZ_of_zone`/QRRT's
  `birthOp_eq_zoneR_loc` truncated at a horizon `N ≤ jOf` (proved);
* `HgAt` (the `hg` clause at one clock), `recClos_sub_Kz`, `tested_of_meets_Kz`, `gapOK_congr`,
  `clock_runR_eq`, **`hgAt_of_birthOp`** (proved);
* **`hgFrz_of_birthOpN`**: `HgFrzStmtK` (W5 on `Kz`, the consumer form of `QRS5V.hres_D8_root`) from the leaf
  `BirthOpNStmt`; **`birthOpN_of_zoneN`**: `BirthOpNStmt` from the leaf `ZoneNStmt` (horizon-`N` zone bundle
  of the pair); **`hgFrzR_F3g`**: `QRS5O.HgFrzStmtR` at `F3g` from `ZoneNStmt`.
* **`PairIn.asg`** (truth question): `asgMR_of_parts` reduces it to `AsgTst` (tested births, open input of
  QUZ's agreement), `PendIn` ((G4) for pending records) and `PostSpan` (every atom of the formal pass state
  of clock `k` spans fewer than `3 max(a_{k+1}, a_{k+2})` final cells). The width `PostSpan` is TRUE on paper
  (log §2); the `out` clause at ring births follows from it (`asgOut_ring`) because the zone radius is at
  least the width (`width_le_rho`).

Frozen leaves (`def … : Prop`, nothing assumed): `ZoneNStmt`, `PostSpanStmt`, `PendInStmt`, `AsgTstStmt`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset
open ImbrieModel PX PX.PW PX.RS

namespace QRS5W5

open I1RLDefs QLRun PX.FC I1OpRun I1WRun QUO2aRun QRS5
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeRun QUGCeZone QUZ

variable {L : ℕ}

/-! ## 1. Geometry on the boxes `Kz` (W4's steps (a), (b), any provider) -/

section Geo
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **The closure of a record booked in `Kz (k+1)` lies in `Kz k`**, any provider run (`QRS5O.recClos_sub_KzO`
on the repaired radius: the decrement `3 max(a_{k+1}, a_{k+2})` covers the atom width `3 a_{k+1}`). -/
theorem recClos_sub_Kz {r : RowKey} {y : coords e → ℝ} (RR : QRS5P.RowReg F par' γ L e r y) (R : Prov L)
    (cn : TabMode)
    (hspan : ∀ k ≤ jOf F.par e,
      AtomSpan (partF F par' γ L e r y) (runLD F par' γ L e r (F.D L) y k).Y (3 * aR F γ e y (k + 1)))
    {k : ℕ} (hk : k < jOf F.par e) (i : (runR F par' γ L e r R cn y k).Y.st.ord.idx)
    (hi : (runR F par' γ L e r R cn y k).Y.st.part.phys ((runR F par' γ L e r R cn y k).Y.st.ord.entry i).book
      ⊆ Kz F par' γ L e r y (k + 1)) :
    QULocShell.recClos (runR F par' γ L e r R cn y k).Y i ⊆ Kz F par' γ L e r y k := by
  have hB := QRS5P.prov_book RR R cn k hk.le
  have hsp := QRS5Z.span_prov RR R cn (hspan k hk.le)
  have hd := span_le_dec F γ e y k
  have e1 := rho_succ F γ e y k
  unfold Kz at hi ⊢
  refine QRS5O.recClos_sub_boxZ hB hsp (hi.trans (boxZ_anti ?_))
  omega

/-- **A birth whose guard meets some box `Kz m` is tested** (ring guards miss every box). -/
theorem tested_of_meets_Kz {r : RowKey} {y : coords e → ℝ} {j m : ℕ}
    {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ I1OpRun.birthsAt (decH r.1) j) (hj : j < jOf F.par e)
    (hm : (clip L q.2.2 ∩ Kz F par' γ L e r y m).Nonempty) : Tested F γ L e r y j q :=
  (tested_or_ring F γ L e r y hq hj).resolve_right fun hR =>
    Finset.not_disjoint_iff_nonempty_inter.2 hm (disjoint_boxZ (ring_mem_ringCells hR))

/-- `Kz` decreases with the clock. -/
theorem Kz_anti' {r : RowKey} {y : coords e → ℝ} {j j' : ℕ} (h : j ≤ j') :
    Kz F par' γ L e r y j' ⊆ Kz F par' γ L e r y j :=
  QRRT.Kz_anti h

end Geo

/-! ## 2. The zone locality of a pair of provider runs, truncated at a horizon `N` -/

section Horizon
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **`QRS5.ZoneInTR` truncated at the horizon `N ≤ jOf`**: the clock facts `ClockATR` and the spans at the
clocks `< N` only, plus the static clauses read by `runTZ_of_zone` (guards in one final cell, (A0)). -/
structure ZoneInTRN (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R1 R2 : Prov L) (cn : TabMode) (N : ℕ) : Prop where
  hN : N ≤ jOf F.par e
  clock : ∀ j < N, ClockATR par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y)
    (fun j => Kz F par' γ L e r y (j + 1)) j
  span : ∀ j < N,
    AtomSpan (partF F par' γ L e r y) (runR F par' γ L e r R1 cn y j).Y (3 * aR F γ e y (j + 1)) ∧
    AtomSpan (partF F par' γ L e r y) (runR F par' γ L e r R2 cn y j).Y (3 * aR F γ e y (j + 1))
  guards : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1).trips j,
    ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r y).cell f
  hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S

/-- **`QRS5.runTZ_of_zone` at the horizon `N`.** -/
theorem runTZ_of_zoneN {r : RowKey} {y : coords e → ℝ} {R1 R2 : Prov L} {cn : TabMode} {N : ℕ}
    (Z : ZoneInTRN F par' γ L e r y R1 R2 cn N)
    (hT : ∀ j < N,
      LocEq (Kz F par' γ L e r y (j + 1))
          (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R1 cn y j))
          (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R2 cn y j)) →
        ∀ c, Tested F γ L e r y j c → (clip L c.2.1).Nonempty →
          clip L c.2.2 ⊆ Kz F par' γ L e r y (j + 1) →
          R1 j c (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R1 cn y j)) =
            R2 j c (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R2 cn y j))) :
    RunTZ par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0 (startL F par' γ L e r y)
      I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y) (fun j => Kz F par' γ L e r y (j + 1))
      (fun j => Kz F par' γ L e r y (j + 1)) (fun j => Kz F par' γ L e r y (j + 1))
      (fun j => Kz F par' γ L e r y (j + 1)) (fun j => Kz F par' γ L e r y (j + 1)) N :=
  { hk := rfl
    hs := decH_sorted r.1
    hA := Z.hA
    mK := fun j => Kz_succ_sub j
    Km1 := fun j => subset_rfl
    clock := fun j hj => by
      have hjO : j < jOf F.par e := lt_of_lt_of_le hj Z.hN
      have hsp := Z.span j hj
      have e1 := rho_succ F γ e y j
      have hd := span_le_dec F γ e y j
      have pc : I1RPShell.PosClos (Kz F par' γ L e r y (j + 1)) (Kz F par' γ L e r y j)
          (runR F par' γ L e r R1 cn y j).Y := by
        unfold Kz; rw [e1]; exact posClos_zone (atomSpan_mono hsp.1 hd)
      have pc' : I1RPShell.PosClos (Kz F par' γ L e r y (j + 1)) (Kz F par' γ L e r y j)
          (runR F par' γ L e r R2 cn y j).Y := by
        unfold Kz; rw [e1]; exact posClos_zone (atomSpan_mono hsp.2 hd)
      have ac : QLShell.AllClos (Kz F par' γ L e r y (j + 1)) (Kz F par' γ L e r y j)
          (runR F par' γ L e r R1 cn y j).Y := by
        unfold Kz; rw [e1]; exact allClos_zone (atomSpan_mono hsp.1 hd)
      have ac' : QLShell.AllClos (Kz F par' γ L e r y (j + 1)) (Kz F par' γ L e r y j)
          (runR F par' γ L e r R2 cn y j).Y := by
        unfold Kz; rw [e1]; exact allClos_zone (atomSpan_mono hsp.2 hd)
      refine (Z.clock j hj).toTZ (F.D L) pc pc' ac ac'
        ⟨Kz F par' γ L e r y (j + 1), boxOK_zone (Z.guards j hjO)⟩ ?_
      intro hloc c hc' hB hn hS
      have hcb : c ∈ I1OpRun.birthsAt (decH r.1) j := hc'
      rcases tested_or_ring F γ L e r y hcb hjO with ht | hr
      · exact hT j hj hloc c ht hB hS
      · exact absurd (ringFar_zone (F := F) (par' := par') r y j c hr)
          (Finset.not_disjoint_iff_nonempty_inter.2 hn) }

/-- **The birth matrices of the two runs agree in the zone at every clock `j < N`** (QRRT's
`birthOp_eq_zoneR_loc` at the horizon `N`): tested births of both runs given by ONE local provider `R0`. -/
theorem birthOp_eqN {r : RowKey} {y : coords e → ℝ} {R1 R2 R0 : Prov L} {cn : TabMode} {N : ℕ}
    (hR0 : LocalProv (WT F par' γ (ofBox e y)).P R0)
    (hT : ∀ j q, Tested F γ L e r y j q → ∀ Z : GState L, R1 j q Z = R0 j q Z ∧ R2 j q Z = R0 j q Z)
    (Z : ZoneInTRN F par' γ L e r y R1 R2 cn N) {j : ℕ} (hj : j < N)
    {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ (decH r.1).trips j) (hB : (clip L c.2.1).Nonempty)
    (hS : clip L c.2.2 ⊆ Kz F par' γ L e r y (j + 1)) :
    birthOp (WT F par' γ (ofBox e y)).P
        (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R2 cn y j)) c.1 c.2.1 =
      birthOp (WT F par' γ (ofBox e y)).P
        (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R1 cn y j)) c.1 c.2.1 := by
  have hrun := runTZ_of_zoneN Z fun j hj hloc c ht hB hS => by
    rw [(hT j c ht _).1, (hT j c ht _).2]
    exact agree_of_local hloc (Z.clock j hj).gs (Z.clock j hj).gs' hR0 j ht.1 hB hS
  have hc' := hrun.clock j hj
  have hloc := locRTZ par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0 (startL F par' γ L e r y)
    I1Geom.reg0 (decH r.1) (F.D L) hrun j hj.le
  obtain ⟨ev, hv⟩ := QPLR.locEq_trans (QUZ.C.passLocZ (hrun.mK j) hc'.pass hloc) hc'.lg'.symm
  have hbq := QPGLoc.b_eq_of (P := (WT F par' γ (ofBox e y)).P) (P' := (WT F par' γ (ofBox e y)).P)
    rfl ev.k_eq
  exact QPGLoc.birthOp_eq ev hv hbq (QPRLV2.AsgIn.mono ((Z.clock j hj).gs.asg c hc hB hS) hS)
    (QPRLV2.AsgIn.mono ((Z.clock j hj).gs'.asg c hc hB hS) hS)

end Horizon

/-! ## 3. Gate one from the birth-matrix agreement; the induction -/

section Gate
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **The `hg` clause of `ProvRG` at one clock** (tables mode `false`). -/
def HgAt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R : Prov L) (k : ℕ) : Prop :=
  ∀ i, (runR F par' γ L e r R (fun _ _ => false) y k).Y.st.part.phys
      ((runR F par' γ L e r R (fun _ _ => false) y k).Y.st.ord.entry i).book ⊆
        Kz F par' γ L e r y (k + 1) →
    ∀ c ∈ I1WPrim.coreUnits (L := L) (runR F par' γ L e r R (fun _ _ => false) y k).F
        (runR F par' γ L e r R (fun _ _ => false) y k).gt,
      (c.1 ∩ QULocShell.recClos (runR F par' γ L e r R (fun _ _ => false) y k).Y i).Nonempty → c.2 = 1

/-- `GapOK` reads the state only through its clock and the birth matrix. -/
theorem gapOK_congr {W : WPar} {ω : Disorder} {o : ℤ} {Z Z' : GState L} {q : PP.Iv × PP.Iv × PP.Iv}
    (hk : Z.st.k = Z'.st.k) (hb : birthOp W.P Z q.1 q.2.1 = birthOp W.P Z' q.1 q.2.1)
    (h : I1WAgree.GapOK W ω o Z q) : I1WAgree.GapOK W ω o Z' q := by
  unfold I1WAgree.GapOK at h ⊢
  rw [← hk, ← hb]
  exact h

/-- The PX clock of a provider run does not depend on the provider. -/
theorem clock_runR_eq (r : RowKey) (R1 R2 : Prov L) (cn : TabMode) (y : coords e → ℝ) (j : ℕ) :
    (runR F par' γ L e r R1 cn y j).Y.st.k = (runR F par' γ L e r R2 cn y j).Y.st.k := by
  induction j with
  | zero => rfl
  | succ j ih => rw [QUCore.clock_runR, QUCore.clock_runR, ih]

/-- **Gate one from the birth-matrix agreement** (any provider `R`, clock `k < jOf`): if at every clock
`j < k` the birth matrix of every tested birth with guard in `Kz (j+1)` is the same at the pass state of the
`R` run as at the own pass state, then `R` satisfies the `hg` clause at clock `k`. W4's geometry places every
core met by an in-zone closure at such a birth; `Dr''` tests its gap on the own side. -/
theorem hgAt_of_birthOp {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ} (hy : y ∈ Dr'' F par' γ L e n r)
    (S : QRS5S.PairIn F par' γ L e r.1 y) (R : Prov L) {k : ℕ} (hk : k < jOf F.par e)
    (hb : ∀ j < k, ∀ q, Tested F γ L e r.1 y j q → (clip L q.2.1).Nonempty →
      clip L q.2.2 ⊆ Kz F par' γ L e r.1 y (j + 1) →
      birthOp (WT F par' γ (ofBox e y)).P
          (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r.1 R (fun _ _ => false) y j)) q.1 q.2.1 =
        birthOp (WT F par' γ (ofBox e y)).P
          (wPassC par' (WT F par' γ (ofBox e y))
            (runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y j)) q.1 q.2.1) :
    HgAt F par' γ L e r.1 y R k := by
  intro i hi c hc hmeet
  have RR := QRS5P.rowReg hL hne hy
  have hcl := recClos_sub_Kz RR R (fun _ _ => false) (fun k hk' => S.span0 k hk') hk i hi
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hc
  obtain ⟨j, hjk, q, hq, hqB, hgt⟩ := QRS5O.w4_link r.1 R (fun _ _ => false) y k P hP
  have hj : j < jOf F.par e := by omega
  have hBS : clip L P.iv ⊆ clip L q.2.2 := by
    obtain ⟨β, hβ, -, hqe⟩ := I1TAdm.mem_birthsAt.1 hq
    rw [← hqB, hqe]
    exact RS.clip_mono (RR.hA β hβ).2
  have hm : (clip L q.2.2 ∩ Kz F par' γ L e r.1 y k).Nonempty := by
    obtain ⟨z, hz⟩ := hmeet
    rw [Finset.mem_inter] at hz
    exact ⟨z, Finset.mem_inter.2 ⟨hBS hz.1, hcl hz.2⟩⟩
  have hT : Tested F γ L e r.1 y j q := tested_of_meets_Kz (par' := par') hq hj hm
  have hS : clip L q.2.2 ⊆ Kz F par' γ L e r.1 y (j + 1) := by
    obtain ⟨f, hf⟩ := (QRS5P.local_clauses RR).1 j hj q hq
    exact (sub_boxZ_of_cell hf hm).trans (Kz_anti' (by omega))
  have hB : (clip L q.2.1).Nonempty := by
    obtain ⟨z, hz⟩ := hmeet
    rw [Finset.mem_inter] at hz
    exact ⟨z, by rw [hqB]; exact hz.1⟩
  have hgo := gapOK_of_tested hy hT
  have hb' := hb j hjk q hT hB hS
  rw [QUO2aRun.runR_own] at hb'
  have hck := clock_runR_eq (F := F) (par' := par') (γ := γ) (L := L) (e := e) r.1 (ownAt F γ L e y) R
    (fun _ _ => false) y j
  rw [QUO2aRun.runR_own] at hck
  have hgo' : I1WAgree.GapOK (WT F par' γ (ofBox e y)) (ofBox e y) 0
      (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r.1 R (fun _ _ => false) y j)) q :=
    gapOK_congr (Z := wPassC par' (WT F par' γ (ofBox e y)) (runL F par' γ L e r.1 y j))
      (Z' := wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r.1 R (fun _ _ => false) y j))
      hck hb'.symm hgo
  show (_ : ℝ × ℝ).1 = 1
  rw [hgt]
  exact I1WAgree.birthGate_one par'.ϑ_one hgo'

/-- **FROZEN leaf for W5 (the birth-matrix agreement of the pair at clocks `< N`).** At a point `y` of a
witnessed row, with `FrzOut` (ring frames supported off the zone), `PairIn`, `PassL`, `ProvRG` of the own
provider at `y`, `reg` of `ringFrz` and `hg` of `ringFrz` at the clocks `< N`: at every clock `j < N` the
birth matrix of every tested birth with guard in `Kz (j+1)` is the same at the `ringFrz` pass state as at the
own pass state. Proved from `ZoneNStmt` (`birthOpN_of_zoneN`). -/
def BirthOpNStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  ∀ {Cc θ0 β' : ℝ} {Kc : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc →
  ∀ (n : ℕ) (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
  ∀ (x : coords e → ℝ), ∀ y ∈ Dr'' F par' γ L e n r, ∀ T : Bix → Prop,
    (∀ j q', Tested F γ L e r.1 y j q' → T (j, q')) →
    QRS5V.FrzOut F par' γ L e r.1 T x y →
    QRS5S.PairIn F par' γ L e r.1 y → QRS5V.PassL F par' γ L e r.1 y →
    QRS5V.ProvRG F par' γ L e r.1 y (ownAt F γ L e y) →
    (∀ k < jOf F.par e,
      RegF (runR F par' γ L e r.1 (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y)
        (fun _ _ => false) y k)) →
    ∀ N ≤ jOf F.par e,
    (∀ k < N, HgAt F par' γ L e r.1 y
      (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y) k) →
    ∀ j < N, ∀ q, Tested F γ L e r.1 y j q → (clip L q.2.1).Nonempty →
      clip L q.2.2 ⊆ Kz F par' γ L e r.1 y (j + 1) →
      birthOp (WT F par' γ (ofBox e y)).P
          (wPassC par' (WT F par' γ (ofBox e y))
            (runR F par' γ L e r.1 (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y)
              (fun _ _ => false) y j)) q.1 q.2.1 =
        birthOp (WT F par' γ (ofBox e y)).P
          (wPassC par' (WT F par' γ (ofBox e y))
            (runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y j)) q.1 q.2.1

/-- **FROZEN leaf for W5 (W5a, Sonnet): the horizon-`N` zone bundle of the pair (own, `ringFrz`).** Same
hypotheses as `BirthOpNStmt`; conclusion `ZoneInTRN` of the pair at the horizon `N`. Route: horizon copies of
`QRS5V.zc_rowP` (via `QRS5Z.zc_runP` at `N`), `QRS5Z.lg_of_zc`, `QRS5Z.zpass_of_zc`, `QRS5.zone_of_run` (via
`QRS5.zinv_runR` at `N`) for `ringFrz`; `QRS5V.rotSupp_ringFrz_pass`, `QRS5Z.gs_prov`, `QRS5Z.span_prov`,
`QRS5P.prov_*` per clock; the own provider's full-horizon facts from `QRS5V.provIn_own'` and
`QRS5Z.provResid_of_in`; assembly as `QRS5.zoneInTR_of_run`. -/
def ZoneNStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  ∀ {Cc θ0 β' : ℝ} {Kc : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc →
  ∀ (n : ℕ) (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
  ∀ (x : coords e → ℝ), ∀ y ∈ Dr'' F par' γ L e n r, ∀ T : Bix → Prop,
    (∀ j q', Tested F γ L e r.1 y j q' → T (j, q')) →
    QRS5V.FrzOut F par' γ L e r.1 T x y →
    QRS5S.PairIn F par' γ L e r.1 y → QRS5V.PassL F par' γ L e r.1 y →
    QRS5V.ProvRG F par' γ L e r.1 y (ownAt F γ L e y) →
    (∀ k < jOf F.par e,
      RegF (runR F par' γ L e r.1 (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y)
        (fun _ _ => false) y k)) →
    ∀ N ≤ jOf F.par e,
    (∀ k < N, HgAt F par' γ L e r.1 y
      (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y) k) →
    ZoneInTRN F par' γ L e r.1 y (ownAt F γ L e y)
      (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y) (fun _ _ => false) N

/-- **`BirthOpNStmt` from the horizon zone bundle** (`birthOp_eqN` with `R0 = ownAt y`, local). -/
theorem birthOpN_of_zoneN (hZ : ZoneNStmt F par' γ L e) : BirthOpNStmt F par' γ L e := by
  intro Cc θ0 β' Kc hL n r hne x y hy T hTT hfo S hP G hreg N hN hgN j hj q hT hB hS
  have Z := hZ hL n r hne x y hy T hTT hfo S hP G hreg N hN hgN
  exact birthOp_eqN (R0 := ownAt F γ L e y) (QRS5.ownProv_local _ _)
    (fun j q ht Z => ⟨rfl, by
      show QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y j q Z = _
      unfold QPD8b.ringFrz mixProv
      simp only [hTT j q ht, ↓reduceIte]⟩) Z hj hT.1 hB hS

/-- **W5 on the boxes `Kz`** (the former `QRS5V.HgFrzStmt`, removed as unused and now in the attic, with the family's `LegalRunHyp`, the form consumed by
`QRS5V.hres_D8_root`). -/
def HgFrzStmtK (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  ∀ {Cc θ0 β' : ℝ} {Kc : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc →
  ∀ (n : ℕ) (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
    ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r, ∀ T : Bix → Prop,
    (∀ j q', Tested F γ L e r.1 y j q' → T (j, q')) →
    QRS5S.PairIn F par' γ L e r.1 x → QRS5S.PairIn F par' γ L e r.1 y →
    QRS5V.PassL F par' γ L e r.1 x → QRS5V.PassL F par' γ L e r.1 y →
    QRS5V.ProvRG F par' γ L e r.1 x (ownAt F γ L e x) → QRS5V.ProvRG F par' γ L e r.1 y (ownAt F γ L e y) →
    (∀ k < jOf F.par e,
      RegF (runR F par' γ L e r.1 (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y)
        (fun _ _ => false) y k)) →
    QRS5V.ProvRG F par' γ L e r.1 y (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y)

/-- **W5 (the horizon induction).** `hg` of `ringFrz` at clock `k` from the birth-matrix agreement at the
clocks `j < k` (`hgAt_of_birthOp`), which needs `hg` of `ringFrz` at the clocks `< k` only (`BirthOpNStmt`
at the horizon `N = k`): strong induction on `k`. `FrzOut` comes from the own provider at `x`
(`QRS5V.frzOut_of`). -/
theorem hgFrz_of_birthOpN (hB : BirthOpNStmt F par' γ L e) : HgFrzStmtK F par' γ L e := by
  intro Cc θ0 β' Kc hL n r hne x hx y hy T hTT Sx Sy hPx hPy Gx Gy hreg
  obtain ⟨ω, H, μ, j0, hW⟩ := QPD7.rowWit_of_base hne
  have RRx := QRS5P.rowReg hL hne hx
  have hfo : QRS5V.FrzOut F par' γ L e r.1 T x y :=
    QRS5V.frzOut_of hL hW RRx Sx (QRS5V.provRest'_of RRx hPx Gx) T y
  have key : ∀ k, k < jOf F.par e → HgAt F par' γ L e r.1 y
      (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y) k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      exact hgAt_of_birthOp hL hne hy Sy _ hk fun j hj q hT hBq hS =>
        hB hL n r hne x y hy T hTT hfo Sy hPy Gy hreg k hk.le
          (fun m hm => ih m hm (by omega)) j hj q hT hBq hS
  exact ⟨hreg, fun k hk => key k hk⟩

/-- **W5 from the leaf `ZoneNStmt`.** -/
theorem hgFrz_of_zoneN (hZ : ZoneNStmt F par' γ L e) : HgFrzStmtK F par' γ L e :=
  hgFrz_of_birthOpN (birthOpN_of_zoneN hZ)

end Gate

/-! ## 4. The frozen W5R (`QRS5O.HgFrzStmtR`) at `F3`, `F3g` -/

section Bridge
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- On a nondecreasing schedule `ProvRGR` (boxes `KzO ovRec`) is `ProvRG` (boxes `Kz`). -/
theorem provRG_of_R {r : RowKey} {y : coords e → ℝ} {R : Prov L}
    (hmono : ∀ k, aR F γ e y k ≤ aR F γ e y (k + 1)) (h : QRS5O.ProvRGR F par' γ L e r y R) :
    QRS5V.ProvRG F par' γ L e r y R :=
  ⟨h.reg, fun k hk i hi => h.hg k hk i (by rw [← QRS5R.Kz_eq_KzO_ovRec F γ e par' L r y hmono]; exact hi)⟩

theorem provRGR_of {r : RowKey} {y : coords e → ℝ} {R : Prov L}
    (hmono : ∀ k, aR F γ e y k ≤ aR F γ e y (k + 1)) (h : QRS5V.ProvRG F par' γ L e r y R) :
    QRS5O.ProvRGR F par' γ L e r y R :=
  ⟨h.reg, fun k hk i hi => h.hg k hk i (by rw [QRS5R.Kz_eq_KzO_ovRec F γ e par' L r y hmono]; exact hi)⟩

/-- **`QRS5O.HgFrzStmtR` from `HgFrzStmtK`** on a family whose schedule is nondecreasing at every point. -/
theorem hgFrzR_of_K (hmono : ∀ y : coords e → ℝ, ∀ k, aR F γ e y k ≤ aR F γ e y (k + 1))
    (h : HgFrzStmtK F par' γ L e) : QRS5O.HgFrzStmtR F par' γ L e := by
  intro Cc θ0 β' Kc hL n r hne x hx y hy T hTT Sx Sy hPx hPy Gx Gy hreg
  exact provRGR_of (hmono y)
    (h hL n r hne x hx y hy T hTT Sx Sy (QRS5V.w3_passL_of_passLR (hmono x) hPx)
      (QRS5V.w3_passL_of_passLR (hmono y) hPy) (provRG_of_R (hmono x) Gx) (provRG_of_R (hmono y) Gy) hreg)

/-- **W5R at `F3g Crec`** from the leaf `ZoneNStmt`. -/
theorem hgFrzR_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (hZ : ZoneNStmt (QXFinal3.F3g Crec P q) par' γ L e) :
    QRS5O.HgFrzStmtR (QXFinal3.F3g Crec P q) par' γ L e :=
  hgFrzR_of_K (fun y k => by
      show QPConstEx.aT k ≤ QPConstEx.aT (k + 1)
      have h := (QPConstEx.aT_ratio_nat k).1
      omega) (hgFrz_of_zoneN hZ)

end Bridge

/-! ## 5. `PairIn.asg`: the width of the items at the pass state -/

section Asg
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- The FORMAL state after the pass of clock `k` (the state `PairIn.asg` speaks of). -/
abbrev Zf (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (k : ℕ) : GState L :=
  I1JPass.gpassF (WT F par' γ (ofBox e y)).P (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k)

/-- **Tested births**: the items assigned to a tested birth at the formal pass state lie in its guard. -/
def AsgTst (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) : Prop :=
  ∀ k < jOf F.par e, ∀ c ∈ birthsAt (decH r.1) k, Tested F γ L e r y k c → (clip L c.2.1).Nonempty →
    QULe.AsgInM (WT F par' γ (ofBox e y)).P (clip L c.2.2) (Zf F par' γ L e r y k) c.1 c.2.1

/-- **Pending records** assigned to any birth (with `B` meeting the volume) lie in its guard ((G4): base
`⊆ clip B`, `book ⊆ base`, (P2)). -/
def PendIn (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) : Prop :=
  ∀ k < jOf F.par e, ∀ c ∈ birthsAt (decH r.1) k, (clip L c.2.1).Nonempty → ∀ q,
    AsgPend (WT F par' γ (ofBox e y)).P (Zf F par' γ L e r y k) c.1 q →
      pSupp (Zf F par' γ L e r y k) q ⊆ clip L c.2.2 ∧ ((Zf F par' γ L e r y k).ori q).I.Nonempty

/-- **The width at the pass state**: every atom of the formal state after the pass of clock `k` spans fewer
than `3 max(a_{k+1}, a_{k+2})` cells of the final partition (old atoms: `span0`, `< 3 a_{k+1}`; promoted
atoms: booking of a selected record, `RecSpanL2`, `< 3 a_{k+2}`, their `I⁰` being that booking). -/
def PostSpan (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) : Prop :=
  ∀ k < jOf F.par e, AtomSpan (partF F par' γ L e r y) (Zf F par' γ L e r y k)
    (3 * max (aR F γ e y (k + 1)) (aR F γ e y (k + 2)))

/-- The zone radius of the value box of clock `k` is at least the width at the pass state. -/
theorem width_le_rho (y : coords e → ℝ) (k : ℕ) :
    3 * max (aR F γ e y (k + 1)) (aR F γ e y (k + 2)) ≤ rho F γ e y (k + 1) := by
  rw [rho_succ]
  omega

/-- **The `out` clause at a RING birth from the width**: an atom assigned to a ring birth touches a ring cell
(a site of its booking, resp. table core, lies in `B ⊆ S`), spans fewer than `rho (k+1) + 1` final cells,
hence misses `Kz (k+1)`; pending records lie in the guard. -/
theorem asgOut_ring {r : RowKey} {y : coords e → ℝ} (RR : QRS5P.RowReg F par' γ L e r y)
    (hP : PendIn F par' γ L e r y) (hS : PostSpan F par' γ L e r y) {k : ℕ} (hk : k < jOf F.par e)
    {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ birthsAt (decH r.1) k) (hR : Ring F γ L e r y k c)
    (hB : (clip L c.2.1).Nonempty) :
    QULe.AsgInM (WT F par' γ (ofBox e y)).P (clip L c.2.2 ∪ (Kz F par' γ L e r y (k + 1))ᶜ)
      (Zf F par' γ L e r y k) c.1 c.2.1 := by
  have hBS : clip L c.2.1 ⊆ clip L c.2.2 := by
    obtain ⟨β, hβ, -, hqe⟩ := I1TAdm.mem_birthsAt.1 hc
    rw [hqe]
    exact RS.clip_mono (RR.hA β hβ).2
  refine ⟨fun j hj => ?_, fun q hq => ?_⟩
  · obtain ⟨s, hs⟩ := (I1RLStep.asgAtom_iff _ _ _).1 hj
    rw [Finset.mem_inter] at hs
    have hd := QRS5O.disjoint_boxZ_of_touch (ρ := rho F γ e y (k + 1)) (hS k hk j)
      (by have := width_le_rho (F := F) (γ := γ) y k; omega)
      (I1RLStep.aset_sub _ j hs.1) (ring_mem_ringCells hR s (hBS hs.2))
    intro z hz
    exact Finset.mem_union_right _ (Finset.mem_compl.2 (Finset.disjoint_left.1 hd hz))
  · have h := hP k hk c hc hB q hq
    exact ⟨h.1.trans Finset.subset_union_left, h.2⟩

/-- **`PairIn.asg` from its three parts**: tested births (`AsgTst`), pending records (`PendIn`) and the
width at the pass state (`PostSpan`). A birth whose guard lies in `Kz (k+1)` is tested; at a ring birth the
`out` clause is `asgOut_ring`. -/
theorem asgMR_of_parts {r : RowKey} {y : coords e → ℝ} (RR : QRS5P.RowReg F par' γ L e r y)
    (hT : AsgTst F par' γ L e r y) (hP : PendIn F par' γ L e r y) (hS : PostSpan F par' γ L e r y) :
    ∀ k < jOf F.par e, QULh.AsgMR (WT F par' γ (ofBox e y)).P (Zf F par' γ L e r y k)
      (birthsAt (decH r.1) k) (Kz F par' γ L e r y (k + 1)) := by
  intro k hk
  refine ⟨fun c hc hB hSV => ?_, fun c hc hB => ?_⟩
  · have hBS : clip L c.2.1 ⊆ clip L c.2.2 := by
      obtain ⟨β, hβ, -, hqe⟩ := I1TAdm.mem_birthsAt.1 hc
      rw [hqe]
      exact RS.clip_mono (RR.hA β hβ).2
    obtain ⟨z, hz⟩ := hB
    have ht : Tested F γ L e r y k c :=
      tested_of_meets_Kz (par' := par') hc hk ⟨z, Finset.mem_inter.2 ⟨hBS hz, hSV (hBS hz)⟩⟩
    exact hT k hk c hc ht ⟨z, hz⟩
  · rcases tested_or_ring F γ L e r y hc hk with ht | hR
    · have h := hT k hk c hc ht hB
      exact ⟨fun j hj => (h.atom j hj).trans Finset.subset_union_left,
        fun q hq => ⟨(h.pend q hq).1.trans Finset.subset_union_left, (h.pend q hq).2⟩⟩
    · exact asgOut_ring RR hP hS hk hc hR hB

/-- **FROZEN leaf (W5-asg-1, Sonnet): the width at the pass state.** At every point of a witnessed row, from
`span0` (the `PairIn` field): every atom of the formal pass state of clock `k` spans fewer than
`3 max(a_{k+1}, a_{k+2})` final cells. -/
def PostSpanStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  ∀ {Cc θ0 β' : ℝ} {Kc : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc →
  ∀ (n : ℕ) (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → ∀ y ∈ Dr'' F par' γ L e n r,
    (∀ j ≤ jOf F.par e,
      AtomSpan (partF F par' γ L e r.1 y) (runLD F par' γ L e r.1 (F.D L) y j).Y (3 * aR F γ e y (j + 1))) →
    PostSpan F par' γ L e r.1 y

/-- **FROZEN leaf (W5-asg-2, Sonnet): (G4) for pending records at the formal pass state, at every point**
(`QULr.g4F_loc` at the witness sample, carried to `y` by the roster renaming; `QULr.pSupp_sub_of_g4`). -/
def PendInStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  ∀ {Cc θ0 β' : ℝ} {Kc : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc →
  ∀ (n : ℕ) (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → ∀ y ∈ Dr'' F par' γ L e n r,
    PendIn F par' γ L e r.1 y

/-- **FROZEN leaf (W5-asg-3, open input of QUZ): tested births at the formal pass state, every point.**
Same content as `QUZx.asgIn_tst` (via `QUZx.asgMR_witA`: agreement of the formal runs after the pass on `A`
(E2 item 5) and the atom reach `KmG → A`, tested guards in `KmG` by `hSm`), in metadata form. -/
def AsgTstStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  ∀ {Cc θ0 β' : ℝ} {Kc : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc →
  ∀ (n : ℕ) (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → ∀ y ∈ Dr'' F par' γ L e n r,
    AsgTst F par' γ L e r.1 y

/-- **`PairIn` from `span0` and the three asg leaves** (any family with `LegalRunHyp`). -/
theorem pairIn_of_leaves {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (h1 : PostSpanStmt F par' γ L e)
    (h2 : PendInStmt F par' γ L e) (h3 : AsgTstStmt F par' γ L e) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ} (hy : y ∈ Dr'' F par' γ L e n r)
    (hspan : ∀ j ≤ jOf F.par e,
      AtomSpan (partF F par' γ L e r.1 y) (runLD F par' γ L e r.1 (F.D L) y j).Y (3 * aR F γ e y (j + 1))) :
    QRS5S.PairIn F par' γ L e r.1 y :=
  ⟨asgMR_of_parts (QRS5P.rowReg hL hne hy) (h3 hL n r hne y hy) (h2 hL n r hne y hy)
      (h1 hL n r hne y hy hspan), hspan⟩

end Asg

end QRS5W5
