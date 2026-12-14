import imbrie.QRS5Step
import imbrie.QUGCfRun
import imbrie.QUCoreRest
import imbrie.I1RLDefs
import imbrie.I1RPVal
import imbrie.QLRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QUGCfStep

/-! # QRS5Run · S7: the provider-run induction with ZONE-RELATIVE supports; `locEq_zone` re-proved

Round of 2026-12-09, item S5/S7, prefix `QRS5`. Log: `imbrie/QR_S5_log.md`.

`QUGCfRun.ZoneInT` carries three support clauses that are read OUTSIDE the comparison zone
(`QU_GCF_log.md` F1) and are false at every later state of a row with a ring birth under S1:
`ClockAT.asup`/`asup'` (read by `QLPass.comm_D_sub`), `ZoneInT.asupF`/`asupF'` (read by
`QPRLV2Row.diff_near`), `GuardSepR.aop`/`pop` (read by `QULbSep.birthOp_supp_of`); also the global
`osup`, `sosup`, `spsup`. Here every one of them is replaced by QUSv's zone invariant `QUSv.ZInv Zn`
(every item on its nominal support plus the outside of `Zn`, exactly on it when that lies in `Zn`), and
`GuardSepR` by the booking-only `QUSv.GuardSepZ`; the consumers are QUZc's zone forms of the pass
(`QUZ.C.PassCZ`, `passLocZ`, `QUSv.comm_D_sub_zinv` inside) and the step (`QUZ.C.StepSt2Z`, with
`QRS5.stepLocTZ`), and `eref_diffZ` / `highPos_eqZ` below for the final read (`QUSv.diff_near_zinv`).

* `ClockTZ`, `RunTZ`, **`locRTZ`**: the induction over passes for two provider runs, generic in the boxes
  `K ⊇ Km ⊇ K(·+1)` and in four zone families. The agreement of the two providers (`orc`) may use the
  agreement of the two intermediate states on `Km j` (so state-reading tested providers are admitted).
* `ClockATR`, **`ZoneInTR`** (S7 restatement of `ZoneInT` at QUGCe's zone boxes `Kz`): every support
  clause zone-relative, at the zone `Km j = Kz (j+1)` (run states and intermediate states) and `Kz jOf`
  (final states).
* **`locEq_zoneR`** (frozen tested providers, QUGCf's `hT`), **`locEq_zoneR_loc`** (tested births of both
  runs given by ONE local provider that reads the state: the in-run variant needed by D8's ring half).
* `eref_diffZ`, `highPos_eqZ`; **`feR_eq_zoneR`**, **`feR_eq_zoneR_loc`**, **`hp_eq_zoneR_loc`** (the high
  positive read of D8's `RingInertHP`).
* `zoneInTR_of_exact`: `ZoneInT` together with exact supports of the provider states gives `ZoneInTR`
  (`ZoneInTR` is weaker than `ZoneInT` wherever the latter can hold). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRS5

open I1RLDefs I1RPVal QLRun PX.FC I1WRun QUO2aRun QUGCfStep QUGCfRun

variable {L : ℕ}

/-! ## 1. The clock induction for two provider runs, zone form -/

section Run
variable (par : I1FRun.Params) (W : WPar) (R1 R2 : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
  (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The clock facts of two provider runs at clock `j`, zone form.** QUZc's pass `PassCZ` of the first
run against the second state (zones `Zr j`, `Zr' j` of the two run states), the local Lemma G of the
second run, `InterOK` of both intermediate states, QUZc's `StepSt2Z` at the value box `Km j` (zones
`Zq j`, `Zq' j` of the two intermediate states), the supports `RotSupp` of both providers at `Km j`, and
the agreement of the two providers at the births whose guard meets and lies in `Km j`, which may use the
agreement of the two intermediate states on `Km j` (`orc`). -/
structure ClockTZ (K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)) (j : ℕ) : Prop where
  pass : QUZ.C.PassCZ par W (K j) (Km j) (Zr j) (Zr' j) (wRunR par W R1 cn ω o Y0 F0 H j)
    (wRunR par W R2 cn ω o Y0 F0 H j).Y
  lg' : LocEq (Km j) (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunR par W R2 cn ω o Y0 F0 H j).Y)
  inter : I1RLRun.InterOK (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
  inter' : I1RLRun.InterOK (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))
  step : QUZ.C.StepSt2Z W.P W.P (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
    (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j)) (H.trips j) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (K (j + 1)) (Km j) (Zq j) (Zq' j)
  rot : RotSupp (fun c => R1 j c (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))) (H.trips j) (Km j)
  rot' : RotSupp (fun c => R2 j c (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))) (H.trips j) (Km j)
  orc : LocEq (Km j) (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
      (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j)) →
    ∀ c ∈ H.trips j, (clip L c.2.1).Nonempty → I1RLStepAux.NearK (Km j) c → clip L c.2.2 ⊆ Km j →
      R1 j c (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)) =
        R2 j c (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))

/-- **Two provider runs up to clock `N`, zone form**: start at PX clock `1`, sorted (A0) history, boxes
`K j ⊇ Km j ⊇ K (j + 1)`, `ClockTZ` at every clock `< N`. -/
structure RunTZ (K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  hk : Y0.st.k = 1
  hs : H.Pairwise (fun β β' => β.k ≤ β'.k)
  hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S
  mK : ∀ j, Km j ⊆ K j
  Km1 : ∀ j, K (j + 1) ⊆ Km j
  clock : ∀ j < N, ClockTZ par W R1 R2 cn ω o Y0 F0 H K Km Zr Zr' Zq Zq' j

/-- **The induction over passes for two provider runs, zone form**: for `j ≤ N`,
`LocEq (K j) (wRunR R1 j).Y (wRunR R2 j).Y`. No global support clause is read. -/
theorem locRTZ (D : Diag L) {K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ}
    (h : RunTZ par W R1 R2 cn ω o Y0 F0 H K Km Zr Zr' Zq Zq' N) :
    ∀ j ≤ N, LocEq (K j) (wRunR par W R1 cn ω o Y0 F0 H j).Y (wRunR par W R2 cn ω o Y0 F0 H j).Y := by
  intro j
  induction j with
  | zero =>
    intro _
    exact LocEq.refl _ _
  | succ j ih =>
    intro hj
    have hc := h.clock j (by omega)
    have hpass : LocEq (Km j) (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
        (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j)) :=
      QPLR.locEq_trans (QUZ.C.passLocZ (h.mK j) hc.pass (ih (by omega))) hc.lg'.symm
    have hF : (wRunR par W R2 cn ω o Y0 F0 H (j + 1)).F = (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).F :=
      (wRunR_FK par W ω o Y0 F0 H R2 cn D (j + 1)).1.trans
        (wRunR_FK par W ω o Y0 F0 H R1 cn D (j + 1)).1.symm
    have hx : FH.Reg.cc (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).F =
        FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1) :=
      wRunR_cc par W ω o Y0 F0 H R1 cn D h.hk h.hs (j + 1)
    have hst : QUZ.C.StepSt2Z W.P W.P (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
        (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j)) (H.trips j) (H.trips j)
        (FH.Reg.cc (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).F)
        (FH.Reg.cc (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).F) (K (j + 1)) (Km j) (Zq j) (Zq' j) := by
      rw [hx]; exact hc.step
    have hloc := stepLocTZ D (cn j) (h.Km1 j) hpass hc.inter hc.inter' (I1RLRun.trips_a0 h.hA j) hst
      hc.rot hc.rot' (hc.orc hpass)
    have e1 : FH.stripW (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).Y =
        OutT W.P (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
          (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).F (H.trips j)
          (fun c => R1 j c (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))) (cn j) := rfl
    have e2 : FH.stripW (wRunR par W R2 cn ω o Y0 F0 H (j + 1)).Y =
        OutT W.P (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))
          (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).F (H.trips j)
          (fun c => R2 j c (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))) (cn j) := by
      rw [← hF]
      rfl
    rw [← e1, ← e2] at hloc
    exact QPLR.locEq_trans (QPLR.locEq_stripW _ _)
      (QPLR.locEq_trans hloc (QPLR.locEq_stripW _ _).symm)

end Run

/-! ## 2. The final reads in zone form -/

section Read

/-- `eraseρ` does not change a positive kind. -/
theorem eq_pos_of_eraseρ {k : AtomKind L} {p : ℕ} {x : Fin L} {α : ℝ} {I0 : Finset (Fin L)}
    (h : I1ZDefs.eraseρ k = .pos p x α I0) : k = .pos p x α I0 := by
  cases k with
  | bare b => exact absurd h (by simp [I1ZDefs.eraseρ])
  | pos p' x' α' I0' => exact h
  | table K ρ => exact absurd h (by simp [I1ZDefs.eraseρ])

/-- **The kept-row difference is local, zone form** (`QPRLV2Row.eref_diff` with the global atom supports
`WinClos.asup` replaced by the zone invariants of the two states at zones holding the box `K`, which holds
the window `Iw`). -/
theorem eref_diffZ {K Iw Zn Zn' : Finset (Fin L)} {Y Y' : GState L} (h : LocEq K Y Y')
    (hz : QUSv.ZInv Zn Y.st) (hz' : QUSv.ZInv Zn' Y'.st) (hKZ : K ⊆ Zn) (hKZ' : K ⊆ Zn') (hIw : Iw ⊆ K)
    (hc : ∀ j, ¬ Disjoint (aSupp Y j) Iw → aSupp Y j ⊆ K)
    (hc' : ∀ j, ¬ Disjoint (aSupp Y' j) Iw → aSupp Y' j ⊆ K) {s1 s2 s1' s2' : Config L}
    (h12 : ∀ i, i ∉ Iw → s1 i = s2 i) (h12' : ∀ i, i ∉ Iw → s1' i = s2' i)
    (h1 : ∀ i ∈ K, s1' i = s1 i) (h2 : ∀ i ∈ K, s2' i = s2 i) :
    Weak.eref Y'.st s1' - Weak.eref Y'.st s2' = Weak.eref Y.st s1 - Weak.eref Y.st s2 := by
  obtain ⟨e, hv⟩ := h
  unfold Weak.eref
  rw [← Complex.sub_re, ← Complex.sub_re, QUSv.diff_near_zinv hz' (hIw.trans hKZ') h12',
    QUSv.diff_near_zinv hz (hIw.trans hKZ) h12]
  congr 1
  symm
  refine Finset.sum_bij' (fun j hj => (e.ea ⟨j, hc j (Finset.mem_filter.1 hj).2⟩).1)
    (fun j' hj' => (e.ea.symm ⟨j', hc' j' (Finset.mem_filter.1 hj').2⟩).1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [e.aSupp_ea]
    exact (Finset.mem_filter.1 hj).2
  · intro j' hj'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have := e.aSupp_ea (e.ea.symm ⟨j', hc' j' (Finset.mem_filter.1 hj').2⟩)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    exact (Finset.mem_filter.1 hj').2
  · intro j hj
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  · intro j' hj'
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
  · intro j hj
    have hK := hc j (Finset.mem_filter.1 hj).2
    rw [hv.atom ⟨j, hK⟩]
    have hK' : aSupp Y j ⊆ K := hK
    have hb : Y.st.part.phys (Y.st.atom j).book ⊆ aSupp Y j := Finset.subset_union_left
    have hs : MFI.SupportedOn (aSupp Y j) (Y.st.atom j).op :=
      QLPass.supp_mono (hz.atomIn j (hb.trans (hK'.trans hKZ))) hb
    rw [CrowdedRun.diagonal_reads hs s1 s1' fun i hi => (h1 i (hK' hi)).symm,
      CrowdedRun.diagonal_reads hs s2 s2' fun i hi => (h2 i (hK' hi)).symm]

/-- An atom disjoint from the window contributes nothing to a `dd` read, under the zone invariant at a
zone holding the window. -/
theorem dd_far {Iw Zn : Finset (Fin L)} {Y : GState L} (hz : QUSv.ZInv Zn Y.st) (hIw : Iw ⊆ Zn)
    {u v : Config L} (huv : ∀ i, i ∉ Iw → u i = v i) (j : Y.st.aIdx) (hd : Disjoint (aSupp Y j) Iw) :
    QUCore.dd (Y.st.atom j).op u v = 0 := by
  have hs : MFI.SupportedOn (aSupp Y j ∪ Znᶜ) (Y.st.atom j).op :=
    (hz.atom j).mono (Finset.union_subset_union Finset.subset_union_left subset_rfl)
  unfold QUCore.dd
  rw [CrowdedRun.diagonal_reads hs u v fun i hi => huv i fun hw => by
    rcases Finset.mem_union.1 hi with hi | hi
    · exact Finset.disjoint_left.1 hd hi hw
    · exact (Finset.mem_compl.1 hi) (hIw hw), sub_self]

/-- **The high positive read is local, zone form**: two states agreeing on `K` (which holds the window
`Iw`, both zones holding `K`), every atom meeting the window inside `K` on both sides: the same read of
the positive atoms of grade `≥ m` at two configurations differing only on the window. -/
theorem highPos_eqZ {K Iw Zn Zn' : Finset (Fin L)} {Y Y' : GState L} (h : LocEq K Y Y')
    (hz : QUSv.ZInv Zn Y.st) (hz' : QUSv.ZInv Zn' Y'.st) (hKZ : K ⊆ Zn) (hKZ' : K ⊆ Zn') (hIw : Iw ⊆ K)
    (hc : ∀ j, ¬ Disjoint (aSupp Y j) Iw → aSupp Y j ⊆ K)
    (hc' : ∀ j, ¬ Disjoint (aSupp Y' j) Iw → aSupp Y' j ⊆ K) (m : ℕ) {u v : Config L}
    (huv : ∀ i, i ∉ Iw → u i = v i) :
    QUCore.highPos Y'.st m u v = QUCore.highPos Y.st m u v := by
  obtain ⟨e, hv⟩ := h
  unfold QUCore.highPos
  -- restrict both sums to the atoms meeting the window
  have hr : ∀ (X : GState L) (Zx : Finset (Fin L)), QUSv.ZInv Zx X.st → Iw ⊆ Zx →
      ∑ j ∈ Finset.univ.filter (fun j => QUCore.HighPos X.st m j), QUCore.dd (X.st.atom j).op u v =
        ∑ j ∈ Finset.univ.filter (fun j => QUCore.HighPos X.st m j ∧ ¬ Disjoint (aSupp X j) Iw),
          QUCore.dd (X.st.atom j).op u v := by
    intro X Zx hzx hIx
    rw [← Finset.filter_filter]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hn => ?_
    have hd : Disjoint (aSupp X j) Iw := by
      by_contra hnd
      exact hn (Finset.mem_filter.2 ⟨hj, hnd⟩)
    exact dd_far hzx hIx huv j hd
  rw [hr Y' Zn' hz' (hIw.trans hKZ'), hr Y Zn hz (hIw.trans hKZ)]
  symm
  refine Finset.sum_bij' (fun j hj => (e.ea ⟨j, hc j (Finset.mem_filter.1 hj).2.2⟩).1)
    (fun j' hj' => (e.ea.symm ⟨j', hc' j' (Finset.mem_filter.1 hj').2.2⟩).1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨-, hH, hm⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · obtain ⟨p, x, α, I0, hk, hp⟩ := hH
      have hk' := e.ea_kind ⟨j, hc j hm⟩
      rw [hk] at hk'
      refine ⟨p, x, α, I0, ?_, hp⟩
      exact eq_pos_of_eraseρ hk'
    · rw [e.aSupp_ea]
      exact hm
  · intro j' hj'
    obtain ⟨-, hH, hm⟩ := Finset.mem_filter.1 hj'
    have hea := Equiv.apply_symm_apply e.ea ⟨j', hc' j' hm⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · obtain ⟨p, x, α, I0, hk, hp⟩ := hH
      have hk' := e.ea_kind (e.ea.symm ⟨j', hc' j' hm⟩)
      rw [hea, hk] at hk'
      refine ⟨p, x, α, I0, ?_, hp⟩
      exact eq_pos_of_eraseρ hk'.symm
    · have := e.aSupp_ea (e.ea.symm ⟨j', hc' j' hm⟩)
      rw [hea] at this
      rw [← this]
      exact hm
  · intro j hj
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  · intro j' hj'
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
  · intro j hj
    rw [hv.atom ⟨j, hc j (Finset.mem_filter.1 hj).2.2⟩]

end Read

end QRS5
