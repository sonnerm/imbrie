import imbrie.RPDefs
import imbrie.RSGated

/-! # QPCIIsoOwn (package ISO, steps 2–3): a reachable intermediate register with forward coverage

Round QA (2026-12-07), package **ISO**. Log: `QP_ISO_log.md`.

`TestCtx` gives only the backward invariant `rsB_Inv` for the intermediate register `R1`; `R1` is
not required to be reachable. Here the raise is re-derived from the log with a stronger invariant:

* `Fwd R0 R`: every waiting interval of `R0` lies in a waiting interval of `R` (forward coverage);
  kept by every merge (`fwd_merge`) and raise (`fwd_raise`), hence by `.next` rounds (`fwd_next`)
  and G2 (`coalesce`).
* `raise_of_log_fwd`: a `.raise C` of the log comes from a round at a register `R1*` with
  `rsB_Inv (R.g1 …) R1*` **and** `Fwd (R.g1 …) R1*`.
* `originOK_g1`: (O) passes through G1 (old origins: old waiting objects; seeds with `nz`: their own
  new waiting object).
* `ocohZ`: lemma (a) of the ISO log — a live origin, nonzero at creation, of the (ZN) pass state is
  an origin of the register after G1 with the same interval (`RS.gpass_ocoh` for `gpassZ`; the
  register of `gpassZ` is that of `gpass`). Lemma (b) ("pending op ≠ 0 ⇒ origin live and nz") is
  `PendInter.live` and `PendInter.zero` (`QPCI.passZ_pendInter`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP

namespace QPCI.Iso

/-! ## Forward coverage -/

/-- Forward coverage: every waiting interval of `R0` lies in a waiting interval of `R`. -/
def Fwd (R0 R : PP.Reg) : Prop := ∀ w0 ∈ R0.waiting, ∃ w ∈ R.waiting, w0.iv.Sub w.iv

theorem fwd_refl (R : PP.Reg) : Fwd R R := fun w hw => ⟨w, hw, le_rfl, le_rfl⟩

theorem fwd_merge {R0 R : PP.Reg} (hF : Fwd R0 R) (h : PP.Iv) : Fwd R0 (R.merge h) := by
  intro w0 hw0
  obtain ⟨w, hw, hs⟩ := hF w0 hw0
  by_cases hwh : w.iv.Sub h
  · exact ⟨⟨h, PP.API.mergeReq R h⟩, (PP.API.mem_merge_waiting R h _).mpr (Or.inr rfl),
      PP.A2.sub_trans hs hwh⟩
  · exact ⟨w, PP.API.mem_merge_waiting_of_not_sub hw hwh, hs⟩

theorem fwd_raise {R0 R : PP.Reg} (hF : Fwd R0 R) (C : PP.Iv) (b : ℕ) : Fwd R0 (R.raise C b) := by
  intro w0 hw0
  obtain ⟨w, hw, hs⟩ := hF w0 hw0
  by_cases hwC : w.iv = C
  · exact ⟨⟨w.iv, b⟩, (PP.API.mem_raise_waiting R C b _).mpr (Or.inr ⟨w, hw, hwC, rfl⟩), hs⟩
  · exact ⟨w, (PP.API.mem_raise_waiting R C b _).mpr (Or.inl ⟨w, hw, hwC, rfl⟩), hs⟩

theorem fwd_next (c : PP.StepCfg) (o : PP.Oracle) {R0 R R' : PP.Reg} {ev : PP.Event}
    (h : R.round c o = .next R' ev) (hF : Fwd R0 R) : Fwd R0 R' := by
  have hE : ∀ U ∈ R.eligible c, ∃ w ∈ R.waiting, w.iv = U.iv := by
    intro U hU
    obtain ⟨w, hw, hiv, _⟩ := PP.A6.eligible_mem c R U hU
    exact ⟨w, hw, hiv⟩
  rcases PP.A6.round_next_cases c o R R' ev h with hs | ⟨cs, C, C', hs, hp, rfl, _⟩ |
    ⟨cs, q, _, _, _, rfl, _⟩
  · obtain ⟨h0, rfl, -⟩ := rsB_scanC_stop c R _ [] R' ev hs hE
    exact fwd_merge hF h0
  · exact fwd_merge hF _
  · exact fwd_raise hF _ _

/-- The joint invariant: backward (`rsB_Inv`) and forward coverage. -/
def BF (R0 R : PP.Reg) : Prop := rsB_Inv R0 R ∧ Fwd R0 R

theorem raise_of_run_fwd (c : PP.StepCfg) (o : PP.Oracle) (R0 : PP.Reg) (C : PP.Iv) (f : ℕ) :
    ∀ (R : PP.Reg) (log : List PP.Event) (R' : PP.Reg) (log' : List PP.Event), BF R0 R →
      PP.runFuel c o f R log = .done R' log' → PP.Event.raise C ∈ log' →
      PP.Event.raise C ∈ log ∨
        ∃ R1, BF R0 R1 ∧ R1.round c o = .next (R1.raise C c.b) (.raise C) := by
  induction f with
  | zero => intro R log R' log' _ h; simp [PP.runFuel] at h
  | succ f ih =>
    intro R log R' log' hI h hC
    rcases hc : R.coalesce c R.opCount with _ | ⟨R1, evs⟩
    · simp [PP.runFuel, hc] at h
    · have hI1 : BF R0 R1 :=
        rsB_coalesce_ind c (BF R0)
          (fun R x y hI hf => ⟨rsB_Inv_findPair c hI.1 hf, fwd_merge hI.2 _⟩) _ R R1 evs hI hc
      have hev := (PP.A1Fuel.coalesce_events c _ R R1 evs hc).2
      have hnot : PP.Event.raise C ∉ evs := by
        intro hm
        obtain ⟨x, y, hxy⟩ := hev _ hm
        cases hxy
      cases hr : R1.round c o with
      | next R3 ev =>
        simp only [PP.runFuel, hc, hr] at h
        rcases ih R3 _ R' log' ⟨rsB_Inv_next c o hr hI1.1, fwd_next c o hr hI1.2⟩ h hC with
          hm | hm
        · simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with (hm | hm) | hm
          · exact Or.inl hm
          · exact absurd hm hnot
          · subst hm
            obtain ⟨-, -, -, hR⟩ := PP.A6_raise c o R1 R3 C hr
            subst hR
            exact Or.inr ⟨R1, hI1, hr⟩
        · exact Or.inr hm
      | done R2 evs2 =>
        simp only [PP.runFuel, hc, hr, PP.Result.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.mem_append] at hC
        rcases hC with (hm | hm) | hm
        · exact Or.inl hm
        · exact absurd hm hnot
        · exfalso
          rcases PP.A6.round_done_cases c o R1 R2 evs2 hr with ⟨-, -, rfl⟩ |
            ⟨cs, -, -, -, -, rfl⟩
          · simp at hm
          · obtain ⟨q, -, hq⟩ := List.mem_map.mp hm
            cases hq
      | stuck => simp [PP.runFuel, hc, hr] at h

/-- **A raise in the log comes from a round at a reachable register with forward coverage.** -/
theorem raise_of_log_fwd (c : PP.StepCfg) (o : PP.Oracle) (R : PP.Reg) (C : PP.Iv)
    (h : PP.Event.raise C ∈ (PP.strongRegLog c o R).2) :
    ∃ R1, BF (R.g1 c o.seeds) R1 ∧ R1.round c o = .next (R1.raise C c.b) (.raise C) := by
  unfold PP.strongRegLog at h
  split at h
  · rename_i R' log hd
    rcases raise_of_run_fwd c o _ C _ _ [] R' log ⟨rsB_Inv_refl _, fwd_refl _⟩ hd h with hm | hm
    · simp at hm
    · exact hm
  · simp at h

/-! ## (O) through G1 -/

/-- **(O) after G1**: old origins sit in old waiting objects, nonzero seeds in their own new
waiting object. -/
theorem originOK_g1 (c : PP.StepCfg) (R : PP.Reg) (seeds : List PP.Seed) (hO : R.OriginOK) :
    (R.g1 c seeds).OriginOK := by
  intro o' ho hl hnz
  simp only [PP.Reg.g1, List.mem_append, List.mem_map] at ho
  rcases ho with ho | ⟨s, hs, rfl⟩
  · obtain ⟨w, hw1, hs⟩ := hO o' ho hl hnz
    exact ⟨w, by simp only [PP.Reg.g1, List.mem_append]; exact Or.inl hw1, hs⟩
  · refine ⟨⟨s.iv, c.b⟩, ?_, le_rfl, le_rfl⟩
    simp only [PP.Reg.g1, List.mem_append, List.mem_map]
    right
    refine ⟨s.iv, ?_, rfl⟩
    rw [PP.A4a.mem_dedup]
    right
    simp only [List.mem_map, List.mem_filter]
    exact ⟨s, ⟨hs, hnz⟩, rfl⟩

/-! ## Lemma (a): origins of the (ZN) pass state -/

/-- **Origins after the (ZN) pass and G1** (`RS.gpass_ocoh` for `gpassZ`): every live origin of
the pass state that is nonzero at creation has a nonempty interval and is a live nonzero origin of
the register after G1, with its interval. Old origins: `OCoh`; new ones: the seed of the selected
record, whose interval clips back to `I(B_g)` ((P2) of its `R_g`). -/
theorem ocohZ {L : ℕ} (P : Params) {par : PP.RegParams} (Y : GState L) (R : PP.Reg)
    (hR : RInv par Y R) (hp : PendInter P (gpassZ P Y)) :
    ∀ o', (gpassZ P Y).geo.live o' = true → ((gpassZ P Y).geo.origin o').nz = true →
      ((gpassZ P Y).geo.origin o').I.Nonempty ∧
      ∃ e ∈ R.origins ++ (seedList P Y R).map
          (fun s => (⟨s.iv, s.n, true, s.nz⟩ : PP.Origin)),
        e.live = true ∧ e.nz = true ∧ ((gpassZ P Y).geo.origin o').I = clip L e.iv := by
  intro o' hl hnz
  rcases o' with o0 | ⟨i, hi⟩
  · obtain ⟨hne, e, he, h1, h2, h3⟩ := hR.orig o0 hl hnz
    exact ⟨hne, e, List.mem_append_left _ he, h1, h2, h3⟩
  · have hq := hp.p2.ival (Sum.inl (Sum.inr (Sum.inl ⟨i, hi⟩)))
    have hq' : PKOutputs.IsInterval (Y.st.part.phys (Weak.base Y.st i)) ∧
        (Y.st.part.phys (Weak.base Y.st i)).Nonempty := hq
    refine ⟨hq'.2, ⟨(seedOf P Y R i).iv, (seedOf P Y R i).n, true, (seedOf P Y R i).nz⟩, ?_,
      rfl, hnz, ?_⟩
    · exact List.mem_append_right _ (List.mem_map.2 ⟨seedOf P Y R i,
        List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩, rfl⟩)
    · show Y.st.part.phys (Weak.base Y.st i) =
        clip L (PP.snap R.cells (ivOf (Y.st.part.phys (Weak.base Y.st i))))
      exact (rsG_clip_snap_ivOf hR.part (regInv_cells_disjoint hR.reg) _ hq'.1 hq'.2).symm

end QPCI.Iso
