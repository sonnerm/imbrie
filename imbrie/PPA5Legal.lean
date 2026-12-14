import imbrie.PPA1Stuck
import imbrie.PPA4a
import imbrie.PPA5b
import imbrie.PPA5c

/-!
# PPA5Legal: legality of G2 mergers and `.next`-round mergers

Establishes `MergeLegal` for G2 mergers (`legal_stable`, via `findPair` on a `WFPre` register)
and for the merger events of a `.next` round (`legal_next`: stops of phase C and stop (c2) of
phase P).
-/

namespace PP.A5Legal

/-! ## Small facts -/

theorem tag_le_mass (x : Obj) : x.tag ≤ x.mass := by
  cases x with
  | wait w => exact le_rfl
  | core P => exact le_max_right _ _

theorem one_le_G (par : RegParams) : 1 ≤ par.G := by
  have h := par.G_ge
  have hd := A5Constants.one_sub_inv_qm_pos par
  have hq : (0 : ℝ) < 1 / par.qm := one_div_pos.mpr (A5Constants.qm_pos par)
  have hC := A5Constants.C0_pos par
  have hC6 : 6 ≤ par.C0 := by
    have h1 := par.C0_eq
    have h2 := A5Constants.D0_pos par
    have h3 := A5Constants.qp_pos par
    unfold sCells at h1
    push_cast at h1
    linarith
  have h2 : 2 * par.C0 ≤ 2 * par.C0 / (1 - 1 / par.qm) := by
    rw [le_div_iff₀ hd]
    exact mul_le_of_le_one_right (by linarith) (by linarith)
  linarith

theorem core_mem_ops {R : Reg} {P : Core} (h : Obj.core P ∈ R.ops) : P ∈ R.cores := by
  rcases (API.mem_ops R _).mp h with ⟨w, _, hw⟩ | ⟨Q, hQ, hQe⟩
  · cases hw
  · cases hQe
    exact ((API.mem_exposedCores R _).mp hQ).1

theorem wait_mem_ops {R : Reg} {w : Wait} (h : Obj.wait w ∈ R.ops) : w ∈ R.waiting := by
  rcases (API.mem_ops R _).mp h with ⟨w', hw', hw⟩ | ⟨Q, _, hQe⟩
  · cases hw
    exact hw'
  · cases hQe

/-- A core of a `WFPre` register against a waiting object: the tag is below the mass, and the mass
is `≤ G ×` (K3). -/
theorem core_wait_mass (par : RegParams) (k : ℕ) (R : Reg) (hP : A4a.WFPre par k R)
    (P : Core) (w : Wait) (hPc : P ∈ R.cores) (hw : w ∈ R.waiting) :
    (P.mass : ℝ) ≤ par.G * (w.mass : ℝ) := by
  have h1 : P.tag ≤ par.a k := hP.k5 P hPc
  have h2 : par.a k < w.mass := hP.w w hw
  have ht : (P.tag : ℝ) ≤ (w.mass : ℝ) := by exact_mod_cast (by omega : P.tag ≤ w.mass)
  obtain ⟨hsub, hlen⟩ := hP.k3 P hPc
  have hG := one_le_G par
  have hl : (P.iv.len : ℝ) ≤ (P.guard.len : ℝ) := by exact_mod_cast A4a.len_le_of_sub hsub
  have hw0 : (0 : ℝ) ≤ (w.mass : ℝ) := Nat.cast_nonneg _
  have hmass : (P.mass : ℝ) = max (P.iv.len : ℝ) (P.tag : ℝ) := by
    simp [Core.mass]
  rw [hmass]
  apply max_le
  · calc (P.iv.len : ℝ) ≤ par.G * P.tag := hl.trans hlen
      _ ≤ par.G * w.mass := mul_le_mul_of_nonneg_left ht (by linarith)
  · exact ht.trans (le_mul_of_one_le_left hw0 hG)

/-! ## Case 1: the G2 mergers -/

theorem legal_stable (par : RegParams) (k : ℕ) (R : Reg) (x y : Obj) (hP : A4a.WFPre par k R)
    (h : R.findPair (par.cfg k) = some (x, y)) : MergeLegal par x y := by
  obtain ⟨-, hw, hgap⟩ := A1Fuel.findPair_spec _ R x y h
  obtain ⟨hx, hy⟩ := A1Fuel.findPair_mem _ R x y h
  have hApos := A5Constants.A_pos par
  have hAg := A5Constants.A_le_Ageom par
  have hp := A5Constants.p_pos par
  refine ⟨hw, ?_, ?_, ?_⟩
  · have h2 : (x.iv.gap y.iv : ℝ) ≤ (((par.cfg k).sep (min x.tag y.tag) : ℕ) : ℝ) := by
      exact_mod_cast hgap
    have h1 : (x.iv.gap y.iv : ℝ) ≤ par.A * ((min x.tag y.tag : ℕ) : ℝ) ^ par.p := by
      refine h2.trans ?_
      exact Nat.floor_le (mul_nonneg hApos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hm : ((min x.tag y.tag : ℕ) : ℝ) ≤ min (x.mass : ℝ) (y.mass : ℝ) := by
      rw [Nat.cast_min]
      exact min_le_min (by exact_mod_cast tag_le_mass x) (by exact_mod_cast tag_le_mass y)
    calc (x.iv.gap y.iv : ℝ) ≤ par.A * ((min x.tag y.tag : ℕ) : ℝ) ^ par.p := h1
      _ ≤ par.Ageom * (min (x.mass : ℝ) (y.mass : ℝ)) ^ par.p :=
        mul_le_mul hAg (Real.rpow_le_rpow (Nat.cast_nonneg _) hm hp.le)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hApos.le.trans hAg)
  · intro hxw
    cases x with
    | wait w => simp [Obj.isWait] at hxw
    | core P =>
      cases y with
      | wait w' => exact core_wait_mass par k R hP P w' (core_mem_ops hx) (wait_mem_ops hy)
      | core Q => simp [Obj.isWait] at hw
  · intro hyw
    cases y with
    | wait w => simp [Obj.isWait] at hyw
    | core Q =>
      cases x with
      | wait w' => exact core_wait_mass par k R hP Q w' (core_mem_ops hy) (wait_mem_ops hx)
      | core P => simp [Obj.isWait] at hw

/-! ## Case 2: the event of a `.next` round -/

theorem waitOf_self {R : Reg} (hd : R.waiting.Pairwise (fun w w' => ¬ w.iv.Meets w'.iv))
    {w : Wait} (hw : w ∈ R.waiting) : R.waitOf w.iv = w := by
  unfold Reg.waitOf
  cases hf : R.waiting.find? (fun w' => decide (w'.iv = w.iv)) with
  | none =>
    have := List.find?_eq_none.mp hf w hw
    simp at this
  | some w' =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at h1
    by_contra hne
    have : Std.Symm (fun w w' : Wait => ¬ w.iv.Meets w'.iv) :=
      ⟨fun a b h hm => h ⟨hm.2, hm.1⟩⟩
    have := hd.forall h2 hw (by
      intro he; apply hne; simp [he])
    exact this (by rw [h1]; exact ⟨w.iv.le, w.iv.le⟩)

/-- A member of the eligible list is a waiting object of the register, of mass `≤ a`. -/
theorem elig_wait (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (U : Wait)
    (hU : U ∈ R.eligible (par.cfg k)) : U ∈ R.waiting ∧ U.mass ≤ par.a (k + 1) := by
  obtain ⟨w, hw, hiv, hm⟩ := A6.eligible_mem _ R U hU
  have h1 : U ∈ (sortIvs ((R.waiting.filter (fun w => decide (w.mass ≤ (par.cfg k).a))).map
      Wait.iv)).map R.waitOf := hU
  obtain ⟨I, -, hIU⟩ := List.mem_map.mp h1
  have h2 : U.iv = I := by rw [← hIU]; exact A6.waitOf_iv R I
  have e : U = w := by
    rw [← hIU, ← h2, ← hiv, waitOf_self hWF.wait_disjoint hw]
  subst e
  exact ⟨hw, hm⟩

theorem scanC_stop_cases (c : StepCfg) (R : Reg) (Us : List Wait) :
    ∀ (acc : List (Iv × Iv)) (R' : Reg) (ev : Event), Reg.scanC c R Us acc = .stop R' ev →
      ∃ U ∈ Us,
        (∃ U', R.cand c U.iv = .stopA U' ∧ ev = .stopA (.wait U) (.wait (R.waitOf U'))) ∨
        (∃ P, R.cand c U.iv = .stopB P ∧ ev = .stopB (.wait U) (.core P)) ∨
        (∃ U', R.cand c U.iv = .stopC1 U' ∧ ev = .stopC1 (.wait U) (.wait (R.waitOf U'))) := by
  induction Us with
  | nil => intro acc R' ev h; simp [Reg.scanC] at h
  | cons U Us ih =>
    intro acc R' ev h
    simp only [Reg.scanC] at h
    cases hc : R.cand c U.iv with
    | ok B =>
      rw [hc] at h
      obtain ⟨V, hV, hh⟩ := ih _ _ _ h
      exact ⟨V, List.mem_cons_of_mem _ hV, hh⟩
    | stopA U' =>
      rw [hc] at h
      simp only [Reg.ScanOut.stop.injEq] at h
      exact ⟨U, List.mem_cons_self, Or.inl ⟨U', hc, h.2.symm⟩⟩
    | stopB P =>
      rw [hc] at h
      simp only [Reg.ScanOut.stop.injEq] at h
      exact ⟨U, List.mem_cons_self, Or.inr (Or.inl ⟨P, hc, h.2.symm⟩)⟩
    | stopC1 U' =>
      rw [hc] at h
      simp only [Reg.ScanOut.stop.injEq] at h
      exact ⟨U, List.mem_cons_self, Or.inr (Or.inr ⟨U', hc, h.2.symm⟩)⟩
    | stuck => rw [hc] at h; cases h

theorem pairStop_spec (c : StepCfg) (l : List (Iv × Iv)) (hnd : (l.map Prod.fst).Nodup)
    (C C' : Iv) (h : Reg.pairStop c l = some (C, C')) :
    ∃ B B', (C, B) ∈ l ∧ (C', B') ∈ l ∧ C ≠ C' ∧ B.gap B' ≤ c.sep c.a := by
  induction l with
  | nil => simp [Reg.pairStop] at h
  | cons q rest ih =>
    obtain ⟨C0, B0⟩ := q
    unfold Reg.pairStop at h
    rw [List.map_cons, List.nodup_cons] at hnd
    split at h
    · rename_i q' hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hg := List.find?_some hq'
      have hm := List.mem_of_find?_eq_some hq'
      refine ⟨B0, q'.2, List.mem_cons_self, List.mem_cons_of_mem _ hm, ?_, by simpa using hg⟩
      intro he
      have hmem : q'.1 ∈ rest.map Prod.fst := List.mem_map_of_mem hm
      exact hnd.1 (by show C0 ∈ _; rw [he]; exact hmem)
    · rename_i hn
      obtain ⟨B, B', h1, h2, h3, h4⟩ := ih hnd.2 h
      exact ⟨B, B', List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3, h4⟩

theorem legal_a (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (U : Wait) (hU : U ∈ R.waiting) (hm : U.mass ≤ par.a (k + 1))
    (U' : Iv) (h : R.cand (par.cfg k) U.iv = .stopA U') :
    MergeLegal par (.wait U) (.wait (R.waitOf U')) := by
  obtain ⟨-, -, hgap, hm1, hm2⟩ := A5b.a_bounds par k R hWF hS U hU hm U' h
  obtain ⟨-, -, -, hcons⟩ := A5Constants.constants par
  have hapos : (0 : ℝ) < par.a (k + 1) := by exact_mod_cast par.a_pos _
  have hc := hcons _ _ _ hapos hm1 hm2
  have hA := A5Constants.A_pos par
  have hG := A5Constants.G_pos par
  have hle : (par.G + par.Hexc + 2) * (par.a (k + 1) : ℝ) ^ par.p ≤
      (par.A + 2 * par.G + par.Hexc + 10) * (par.a (k + 1) : ℝ) ^ par.p :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hapos.le _)
  refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
  · show (U.iv.gap (R.waitOf U').iv : ℝ) ≤
      par.Ageom * (min (U.mass : ℝ) (R.waitOf U').mass) ^ par.p
    rw [A6.waitOf_iv]
    linarith
  · intro h; simp [Obj.isWait] at h
  · intro h; simp [Obj.isWait] at h

theorem legal_c1 (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (U : Wait) (hU : U ∈ R.waiting) (hm : U.mass ≤ par.a (k + 1))
    (U' : Iv) (h : R.cand (par.cfg k) U.iv = .stopC1 U') :
    MergeLegal par (.wait U) (.wait (R.waitOf U')) := by
  obtain ⟨-, -, hgap, hm1, hm2⟩ := A5c.c1_bounds par k R hWF hS U hU hm U' h
  obtain ⟨-, hHe, -, hcons⟩ := A5Constants.constants par
  have hapos : (0 : ℝ) < par.a (k + 1) := by exact_mod_cast par.a_pos _
  have hc := hcons _ _ _ hapos hm1 hm2
  have hG := A5Constants.G_pos par
  have ha1 : (1 : ℝ) ≤ par.a (k + 1) := Nat.one_le_cast.mpr (par.a_pos _)
  have hap : (par.a (k + 1) : ℝ) ≤ (par.a (k + 1) : ℝ) ^ par.p := by
    calc (par.a (k + 1) : ℝ) = (par.a (k + 1) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (par.a (k + 1) : ℝ) ^ par.p :=
        Real.rpow_le_rpow_of_exponent_le ha1 par.p_gt.le
  have hp0 : (0 : ℝ) ≤ (par.a (k + 1) : ℝ) ^ par.p := Real.rpow_nonneg hapos.le _
  have h1 : par.G * (par.a (k + 1) : ℝ) ≤ par.G * (par.a (k + 1) : ℝ) ^ par.p :=
    mul_le_mul_of_nonneg_left hap hG.le
  have hle : (par.A + par.G) * (par.a (k + 1) : ℝ) ^ par.p ≤
      (par.A + 2 * par.G + par.Hexc + 10) * (par.a (k + 1) : ℝ) ^ par.p :=
    mul_le_mul_of_nonneg_right (by linarith) hp0
  refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
  · show (U.iv.gap (R.waitOf U').iv : ℝ) ≤
      par.Ageom * (min (U.mass : ℝ) (R.waitOf U').mass) ^ par.p
    rw [A6.waitOf_iv]
    linarith
  · intro h; simp [Obj.isWait] at h
  · intro h; simp [Obj.isWait] at h

theorem legal_c2 (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (U U' : Wait) (hU : U ∈ R.waiting) (hU' : U' ∈ R.waiting)
    (hne : U.iv ≠ U'.iv) (hm : U.mass ≤ par.a (k + 1)) (hm' : U'.mass ≤ par.a (k + 1))
    (B B' : Iv) (hB : R.cand (par.cfg k) U.iv = .ok B) (hB' : R.cand (par.cfg k) U'.iv = .ok B')
    (hgap : B.gap B' ≤ (par.cfg k).sep (par.a (k + 1))) :
    MergeLegal par (.wait U) (.wait U') := by
  obtain ⟨hgap, hm1, hm2⟩ := A5c.c2_bounds par k R hWF hS U U' hU hU' hne hm hm' B B' hB hB' hgap
  obtain ⟨-, -, -, hcons⟩ := A5Constants.constants par
  have hapos : (0 : ℝ) < par.a (k + 1) := by exact_mod_cast par.a_pos _
  have hc := hcons _ _ _ hapos hm1 hm2
  have hG := A5Constants.G_pos par
  have hHe := A5Constants.Hexc_pos par
  have hp0 : (0 : ℝ) ≤ (par.a (k + 1) : ℝ) ^ par.p := Real.rpow_nonneg hapos.le _
  have ha1 : (1 : ℝ) ≤ par.a (k + 1) := Nat.one_le_cast.mpr (par.a_pos _)
  have hap : (par.a (k + 1) : ℝ) ≤ (par.a (k + 1) : ℝ) ^ par.p := by
    calc (par.a (k + 1) : ℝ) = (par.a (k + 1) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (par.a (k + 1) : ℝ) ^ par.p :=
        Real.rpow_le_rpow_of_exponent_le ha1 par.p_gt.le
  have h1 : par.G * (par.a (k + 1) : ℝ) ≤ par.G * (par.a (k + 1) : ℝ) ^ par.p :=
    mul_le_mul_of_nonneg_left hap hG.le
  have hle : (par.A + 2 * par.G) * (par.a (k + 1) : ℝ) ^ par.p ≤
      (par.A + 2 * par.G + par.Hexc + 10) * (par.a (k + 1) : ℝ) ^ par.p :=
    mul_le_mul_of_nonneg_right (by linarith) hp0
  refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
  · show (U.iv.gap U'.iv : ℝ) ≤ par.Ageom * (min (U.mass : ℝ) U'.mass) ^ par.p
    linarith
  · intro h; simp [Obj.isWait] at h
  · intro h; simp [Obj.isWait] at h

theorem legal_b (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (U : Wait) (hU : U ∈ R.waiting) (hm : U.mass ≤ par.a (k + 1))
    (P : Core) (h : R.cand (par.cfg k) U.iv = .stopB P) :
    MergeLegal par (.wait U) (.core P) := by
  have hgap := A5b.gap par k R hWF hS U hU hm P h
  obtain ⟨ht1, ht2, hmm⟩ := A5b.masses par k R hWF hS U hU hm P h
  have hAg : par.Hexc * (1 + (par.G + 2) / par.deltaCut) ≤ par.Ageom := by
    unfold RegParams.Ageom
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hp := A5Constants.p_pos par
  have hHe := A5Constants.Hexc_pos par
  have hd := A5Constants.deltaCut_pos par
  have hG := A5Constants.G_pos par
  have hK : 0 ≤ par.Hexc * (1 + (par.G + 2) / par.deltaCut) := by positivity
  have htm : (P.tag : ℝ) ≤ min ((U.mass : ℕ) : ℝ) (P.mass : ℝ) :=
    le_min (by exact_mod_cast ht1) (by exact_mod_cast ht2)
  have hpow : (P.tag : ℝ) ^ par.p ≤ (min ((U.mass : ℕ) : ℝ) (P.mass : ℝ)) ^ par.p :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) htm hp.le
  refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
  · show (U.iv.gap P.iv : ℝ) ≤ par.Ageom * (min (U.mass : ℝ) (P.mass : ℝ)) ^ par.p
    calc (U.iv.gap P.iv : ℝ) ≤ par.Hexc * (1 + (par.G + 2) / par.deltaCut) * (P.tag : ℝ) ^ par.p :=
          hgap
      _ ≤ par.Ageom * (P.tag : ℝ) ^ par.p :=
          mul_le_mul_of_nonneg_right hAg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ par.Ageom * (min (U.mass : ℝ) (P.mass : ℝ)) ^ par.p :=
          mul_le_mul_of_nonneg_left hpow (hK.trans hAg)
  · intro h; simp [Obj.isWait] at h
  · intro _
    exact hmm

theorem legal_next (par : RegParams) (k : ℕ) (o : Oracle) (R R3 : Reg) (e : Event)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k))
    (hr : R.round (par.cfg k) o = .next R3 e) :
    ∀ x y, e.mergedPair = some (x, y) → MergeLegal par x y := by
  rcases A6.round_next_cases _ o R R3 e hr with hs |
      ⟨cs, C, C', hs, hp, -, hev⟩ | ⟨cs, q, -, -, -, -, hev⟩
  · obtain ⟨U, hU, h⟩ := scanC_stop_cases _ R _ [] R3 e hs
    obtain ⟨hUw, hUm⟩ := elig_wait par k R hWF U hU
    intro x y hxy
    rcases h with ⟨U', hc, rfl⟩ | ⟨P, hc, rfl⟩ | ⟨U', hc, rfl⟩
    · simp only [Event.mergedPair, Option.some.injEq, Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      exact legal_a par k R hWF hS U hUw hUm U' hc
    · simp only [Event.mergedPair, Option.some.injEq, Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      exact legal_b par k R hWF hS U hUw hUm P hc
    · simp only [Event.mergedPair, Option.some.injEq, Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      exact legal_c1 par k R hWF hS U hUw hUm U' hc
  · intro x y hxy
    subst hev
    simp only [Event.mergedPair, Option.some.injEq, Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    obtain ⟨hcs, hok⟩ := A6.scanC_allOk _ R _ [] cs hs
    simp only [List.reverse_nil, List.nil_append] at hcs
    have hnd : (cs.map Prod.fst).Nodup := by
      rw [hcs, List.map_map]
      exact A1Stuck.eligible_nodup par k R hWF
    obtain ⟨B, B', h1, h2, hne, hg⟩ := pairStop_spec _ cs hnd C C' hp
    rw [hcs] at h1 h2
    obtain ⟨U, hU, hUe⟩ := List.mem_map.mp h1
    obtain ⟨U', hU', hUe'⟩ := List.mem_map.mp h2
    simp only [Prod.mk.injEq] at hUe hUe'
    obtain ⟨rfl, rfl⟩ := hUe
    obtain ⟨rfl, rfl⟩ := hUe'
    obtain ⟨hUw, hUm⟩ := elig_wait par k R hWF U hU
    obtain ⟨hUw', hUm'⟩ := elig_wait par k R hWF U' hU'
    obtain ⟨Bu, hBu⟩ := hok U hU
    obtain ⟨Bu', hBu'⟩ := hok U' hU'
    have e1 : candIv (par.cfg k) R U.iv = Bu := by simp [candIv, hBu]
    have e2 : candIv (par.cfg k) R U'.iv = Bu' := by simp [candIv, hBu']
    rw [e1, e2] at hg
    rw [waitOf_self hWF.wait_disjoint hUw, waitOf_self hWF.wait_disjoint hUw']
    exact legal_c2 par k R hWF hS U U' hUw hUw' hne hUm hUm' Bu Bu' hBu hBu' hg
  · intro x y hxy
    subst hev
    simp [Event.mergedPair] at hxy

end PP.A5Legal
