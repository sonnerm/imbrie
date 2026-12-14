import imbrie.FHRun

/-! # FH · tier 2: helper lemmas for `FHTier2.lean` (provers' file) -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.FH
open PX.PW PX.RS PX.RP

/-- `outSt` of two data over states with the same `State` (any registers) agree if the strong
data and releases agree. -/
theorem outSt_congr' {L : ℕ} {st : State L} {G G' : Geo L} {o : st.pend.idx → G.oIdx}
    {o' : st.pend.idx → G'.oIdx} (g : GData (⟨st, G, o⟩ : GState L))
    (g' : GData (⟨st, G', o'⟩ : GState L))
    (h1 : g.toStrongData = g'.toStrongData) (h2 : g.rel = g'.rel) : g.outSt = g'.outSt := by
  obtain ⟨s, rel, ret, geo', omap⟩ := g
  obtain ⟨s', rel', ret', geo'', omap'⟩ := g'
  cases h1
  cases h2
  unfold GData.outSt
  congr 1
  congr 1
  funext q
  cases q <;> rfl

theorem opData_strip_w {L : ℕ} (P : Params) (D : Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (x : CC)
    (R' : PP.Reg) (st : State L) (oI : Type) (og : oI → Origin L) (lv : oI → Bool)
    (orig : st.pend.idx → oI)
    (a1 : Type) (a2 : a1 → Finset (Fin L)) (a3 : a1 → ℕ) (a4 : Type) (a5 : a4 → Finset (Fin L))
    (a6 : a4 → ℕ) (a7 : a4 → Finset (Fin L))
    (b1 : Type) (b2 : b1 → Finset (Fin L)) (b3 : b1 → ℕ) (b4 : Type) (b5 : b4 → Finset (Fin L))
    (b6 : b4 → ℕ) (b7 : b4 → Finset (Fin L)) :
    stripW (opData P D ⟨st, ⟨oI, og, lv, a1, a2, a3, a4, a5, a6, a7⟩, orig⟩ bs x R').out =
    stripW (opData P D ⟨st, ⟨oI, og, lv, b1, b2, b3, b4, b5, b6, b7⟩, orig⟩ bs x R').out := by
  unfold stripW GData.out
  congr 1
  exact outSt_congr' _ _ rfl rfl

/-- Stripped: the waiting objects and cores of the input to `opData` are not read. -/
theorem opData_strip_geo {L : ℕ} (P : Params) (D : Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (x : CC) (R' : PP.Reg) (Z : GState L) :
    stripW (opData P D (⟨Z.st, stripGeo Z.geo, Z.orig⟩ : GState L) bs x R').out =
    stripW (opData P D Z bs x R').out := by
  obtain ⟨st, ⟨oI, og, lv, a1, a2, a3, a4, a5, a6, a7⟩, orig⟩ := Z
  exact opData_strip_w P D bs x R' st oI og lv orig Empty (fun e => e.elim) (fun e => e.elim)
    Empty (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) a1 a2 a3 a4 a5 a6 a7

theorem passGeo_strip {L : ℕ} (P : Params) (Y : GState L) :
    passGeo P (stripW Y) = stripGeo (passGeo P Y) := by
  dsimp only [passGeo, stripGeo, stripW]
  congr 1 <;> (funext o; rcases o with o | i <;> rfl)

theorem gstate_eq {L : ℕ} {st : State L} {G G' : Geo L} {o : st.pend.idx → G.oIdx}
    {o' : st.pend.idx → G'.oIdx} (hG : G = G') (ho : HEq o o') :
    (⟨st, G, o⟩ : GState L) = ⟨st, G', o'⟩ := by
  subst hG
  cases ho
  rfl

/-- The (ZN) pass commutes with stripping. -/
theorem gpassZ_strip {L : ℕ} (P : Params) (Y : GState L) :
    gpassZ P (stripW Y) = stripW (gpassZ P Y) := by
  unfold gpassZ stripW
  refine gstate_eq (passGeo_strip P Y) ?_
  refine heq_of_eq ?_
  funext q
  rcases q with q | z
  · rcases q with q | i | w | w <;> rfl
  · dsimp only [passOrigZ, passOrig]; rfl

/-! ## `opRun` reads only the records of clock `< n` -/

theorem Hist.before_before (H : Hist) {s t : ℕ} (h : s ≤ t) : (H.before t).before s = H.before s := by
  unfold Hist.before
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  by_cases h1 : r.k < s
  · have h2 : r.k < t := by omega
    simp [h1, h2]
  · simp [h1]

theorem Hist.clock_before (H : Hist) (j : ℕ) : (H.before (j + 1)).clock j = H.clock j := by
  unfold Hist.before Hist.clock
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  by_cases h1 : r.k = j
  · have h2 : r.k < j + 1 := by omega
    simp [h1]
  · simp [h1]

theorem opRun_congr {L : ℕ} (P : Params) (D : Diag L) (a : ℕ → ℕ) (Z0 : GState L) (x0 : CC)
    (H H' : Hist) (n : ℕ) (h : ∀ t ≤ n, H.before t = H'.before t) :
    opRun P D a Z0 x0 H n = opRun P D a Z0 x0 H' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := h (n + 1) le_rfl
    have hc : H.clock n = H'.clock n := by
      rw [← Hist.clock_before H n, ← Hist.clock_before H' n, h1]
    have ht : H.trips n = H'.trips n := by unfold Hist.trips; rw [hc]
    show opStep P D (H.trips n) (fRegFrom a x0 H (n + 1)) (opRun P D a Z0 x0 H n) =
      opStep P D (H'.trips n) (fRegFrom a x0 H' (n + 1)) (opRun P D a Z0 x0 H' n)
    rw [ht, ih (fun t ht' => h t (by omega))]
    unfold fRegFrom
    rw [h1]

theorem histOf_lt' (logs : ℕ → List PP.Event) (n : ℕ) : ∀ r ∈ histOf logs n, r.k < n := by
  induction n with
  | zero => intro r hr; simp [histOf] at hr
  | succ n ih =>
    intro r hr
    simp only [histOf, List.mem_append, atClock, List.mem_map] at hr
    rcases hr with hr | ⟨b, -, rfl⟩
    · exact Nat.lt_succ_of_lt (ih r hr)
    · exact Nat.lt_succ_self n

theorem histOf_before_succ (logs : ℕ → List PP.Event) (j t : ℕ) (ht : t ≤ j) :
    (histOf logs (j + 1)).before t = (histOf logs j).before t := by
  unfold Hist.before
  rw [show histOf logs (j + 1) = histOf logs j ++ atClock j (birthsOf (logs j)) from rfl,
    List.filter_append]
  have : (atClock j (birthsOf (logs j))).filter (fun r => decide (r.k < t)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro r hr
    simp only [atClock, List.mem_map] at hr
    obtain ⟨b, -, rfl⟩ := hr
    simp only [decide_eq_true_eq]
    omega
  rw [this, List.append_nil]

theorem histOf_before_le (logs : ℕ → List PP.Event) (t j : ℕ) (htj : t ≤ j) :
    ∀ n, j ≤ n → (histOf logs n).before t = (histOf logs j).before t := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [histOf_before_succ logs n t (htj.trans hn), ih]

/-- Changing only the guard oracle, at the guards the records actually use, keeps `Adm`. -/
theorem Adm.congr_guard {F : FPar} {g1 g2 : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool}
    {x : CC} {H : Hist} (h : Adm F g1 hard x H) (hg : ∀ r ∈ H, g1 r.k r.B = g2 r.k r.B) :
    Adm F g2 hard x H where
  ordered := h.ordered
  sep := h.sep
  recs := fun r hr => by
    have h1 := h.recs r hr
    exact { h1 with guard := by rw [h1.guard, hg r hr] }

theorem histOf_trips (logs : ℕ → List PP.Event) (j : ℕ) :
    (histOf logs (j + 1)).trips j = birthsOf (logs j) := by
  unfold Hist.trips Hist.clock
  rw [show histOf logs (j + 1) = histOf logs j ++ atClock j (birthsOf (logs j)) from rfl,
    List.filter_append]
  have h1 : (histOf logs j).filter (fun r => decide (r.k = j)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro r hr
    have := histOf_lt' logs j r hr
    simp only [decide_eq_true_eq]
    omega
  have h2 : (atClock j (birthsOf (logs j))).filter (fun r => decide (r.k = j)) =
      atClock j (birthsOf (logs j)) := by
    apply List.filter_eq_self.2
    intro r hr
    simp only [atClock, List.mem_map] at hr
    obtain ⟨b, -, rfl⟩ := hr
    simp
  rw [h1, h2, List.nil_append]
  simp only [atClock, List.map_map]
  exact (List.map_congr_left (fun b _ => rfl)).trans (List.map_id _)

end PX.FH
