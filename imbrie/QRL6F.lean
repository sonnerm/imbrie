import imbrie.QRL6
import imbrie.QPPiv9bRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QPClsWin

/-! # QRL6F · L6f: `ClockPlyR` from L6c, L6d and `PointPlyR` from `ClockPlyR`, L6a (M9 L6)

Round of 2026-12-09, item M9 L6, piece L6f. New file; no existing file edited. Work order: `QRL6_workorder.md`.

* `pfTagP_map_snd`: `(tagP … τ p).map Prod.snd = tagged … (toL τ)`.
* `pfTagP_under` / `pfTagP_cnt`: the positions of the entries of `tagP … a p` lie in the subtree of `p`
  (`p` itself or `NodeIn p ·`), and at most `3` entries sit at one position (distinct shell occurrences have
  distinct positions; one occurrence contributes `mtrans (krows …)`, of length `≤ wins.length ≤ 3`).
* `pfTagP_clock`: an entry `(q, σ, h)` of `tagP` has `h.t = σ.clock`.
* `QRL6F.clockPly_of_cd : L6cStmt → L6dStmt → ClockPlyStmt`.
* `QRL6F.pointPly_of : ClockPlyStmt → L6aStmt → PointPlyStmt`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPT2Cat QPT2Cover QPBXT QPBXTC

namespace QRL6F

open CLEx QPBXTCCert QPBXTCCertYC QPClsWin QRL6

/-! ## 1. Pure lemmas on `tagP` -/

section Pure
variable {L : ℕ}

theorem pfFlat {α β : Type} {m : ℕ} (f : Fin m → List α) (g : α → List β) :
    (List.ofFn f).flatten.flatMap g = (List.ofFn fun k => (f k).flatMap g).flatten := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.ofFn_succ, List.flatMap_append, ih (fun k => f k.succ)]

theorem pfFlatMap {α β : Type} {m : ℕ} (f : Fin m → List α) (g : α → β) :
    (List.ofFn f).flatten.map g = (List.ofFn fun k => (f k).map g).flatten := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.ofFn_succ, ih (fun k => f k.succ)]

theorem pfTagP_map_snd (pa : ℕ → Config L) (val : KRow → ℝ) (a : CLEx L) (p : List ℕ) :
    (tagP pa val a p).map Prod.snd = tagged pa val (toL a) := by
  induction a generalizing p with
  | opq e => simp [tagP, tagged, toL, shellRows]
  | un k S z z' a ih =>
    cases k <;>
      simp [tagP, tagged, toL, shellRows, List.flatMap_append, List.map_append, ukOff,
        List.map_map, Function.comp_def, ih]
  | word c S0 z0 z0' a0 m S z z' as ih0 ih =>
    simp only [tagP, tagged, toL, shellRows, List.flatMap_append, List.map_append, ih0, pfFlat,
      pfFlatMap]
    congr 2
    exact congrArg List.ofFn (funext fun k => ih k _)
  | shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ih0 ih =>
    simp only [tagP, tagged, toL, shellRows, List.flatMap_append, List.map_append, ih0, pfFlat,
      pfFlatMap]
    simp [List.map_map, Function.comp_def]
    congr 2
    exact funext fun k => ih k _

theorem pfMt_mem (val : KRow → ℝ) (l : List KRow) (h : KRow) (hh : h ∈ mtrans val l) : h ∈ l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp [mtrans] at hh
  · simp only [mtrans] at hh; split_ifs at hh <;> simp_all
  · simp only [mtrans] at hh; split_ifs at hh <;> simp_all
  · simp only [mtrans] at hh
    generalize hF : [a, b, c].filter (fun h => decide (val h ≠ 0)) = F at hh
    have hFs : ∀ w ∈ F, w ∈ [a, b, c] := fun w hw => by
      rw [← hF] at hw; exact (List.mem_filter.mp hw).1
    rcases F with _ | ⟨x, _ | ⟨y, _ | ⟨z, w⟩⟩⟩
    · simp at hh
    · simp at hh; subst hh; exact hFs _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | hh
      · exact hFs _ (by simp)
      · exact hFs _ (by simp)
      · split_ifs at hh <;> subst hh <;> exact hFs _ (by simp)
    · exact hFs _ hh
  · simpa [mtrans] using hh

theorem pfMt_len (val : KRow → ℝ) (l : List KRow) (hl : l.length ≤ 3) :
    (mtrans val l).length ≤ 3 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp [mtrans]
  · simp only [mtrans]; split_ifs <;> simp
  · simp only [mtrans]; split_ifs <;> simp
  · simp only [mtrans]
    generalize hF : [a, b, c].filter (fun h => decide (val h ≠ 0)) = F
    have hFl : F.length ≤ 3 := by
      rw [← hF]; exact (List.length_filter_le _ _).trans (by simp)
    rcases F with _ | ⟨x, _ | ⟨y, _ | ⟨z, w⟩⟩⟩
    · simp
    · simp
    · simp
    · simpa using hFl
  · exact absurd hl (by simp only [List.length_cons]; omega)

/-- Entries of `tagP` have the clock of their node. -/
theorem pfTagP_clock (pa : ℕ → Config L) (val : KRow → ℝ) (a : CLEx L) (p : List ℕ) :
    ∀ e ∈ tagP pa val a p, e.2.2.t = e.2.1.clock := by
  induction a generalizing p with
  | opq e => simp [tagP]
  | un k S z z' a ih =>
    intro e he
    cases k with
    | shell σ c κ n cn =>
      simp only [tagP, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨h, hh, rfl⟩
      · exact ih _ e he
      · have := pfMt_mem val _ h hh
        simp only [krows, List.mem_map] at this
        obtain ⟨I, _, rfl⟩ := this
        rfl
    | pinch => exact ih _ e (by simpa [tagP, ukOff] using he)
    | offd => exact ih _ e (by simpa [tagP, ukOff] using he)
    | conj T => exact ih _ e (by simpa [tagP, ukOff] using he)
    | note m => exact ih _ e (by simpa [tagP, ukOff] using he)
  | word c S0 z0 z0' a0 m S z z' as ih0 ih =>
    intro e he
    simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn] at he
    rcases he with he | ⟨l, ⟨k, rfl⟩, he⟩
    · exact ih0 _ e he
    · exact ih k _ e he
  | shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ih0 ih =>
    intro e he
    simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn,
      List.mem_map] at he
    rcases he with (he | ⟨h, hh, rfl⟩) | ⟨l, ⟨k, rfl⟩, he⟩
    · exact ih0 _ e he
    · have := pfMt_mem val _ h hh
      simp only [krows, List.mem_map] at this
      obtain ⟨I, _, rfl⟩ := this
      rfl
    · exact ih k _ e he

/-- A row of `krows`: its window is a window of the node and its active sites are sites of `Λ`. -/
theorem pfKrows_row {σ : SInfo L} {pa : ℕ → Config L} {z z' : Config L} {h : KRow}
    (hh : h ∈ krows σ pa z z') : h.I ∈ σ.wins ∧ ∀ x ∈ act h, 0 ≤ x ∧ x < (L : ℤ) := by
  simp only [krows, List.mem_map] at hh
  obtain ⟨I, hI, rfl⟩ := hh
  refine ⟨hI, fun x hx => ?_⟩
  simp only [act, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx
  have key : ∀ (u plus : Config L), x ∈ dset u plus I → 0 ≤ x ∧ x < (L : ℤ) := by
    intro u plus hx'
    simp [dset] at hx'
    obtain ⟨⟨s, -, rfl⟩, -⟩ := hx'
    have := s.2
    omega
  rcases hx.1 with h1 | h1
  · exact key _ _ h1.1
  · exact key _ _ h1.1

/-- Every entry of `tagP` is a row of `krows` of its node (some labels). -/
theorem pfTagP_krows (pa : ℕ → Config L) (val : KRow → ℝ) (a : CLEx L) (p : List ℕ) :
    ∀ e ∈ tagP pa val a p, ∃ z z' : Config L, e.2.2 ∈ krows e.2.1 pa z z' := by
  induction a generalizing p with
  | opq e => simp [tagP]
  | un k S z z' a ih =>
    intro e he
    cases k with
    | shell σ c κ n cn =>
      simp only [tagP, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨h, hh, rfl⟩
      · exact ih _ e he
      · exact ⟨z, z', pfMt_mem val _ h hh⟩
    | pinch => exact ih _ e (by simpa [tagP, ukOff] using he)
    | offd => exact ih _ e (by simpa [tagP, ukOff] using he)
    | conj T => exact ih _ e (by simpa [tagP, ukOff] using he)
    | note m => exact ih _ e (by simpa [tagP, ukOff] using he)
  | word c S0 z0 z0' a0 m S z z' as ih0 ih =>
    intro e he
    simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn] at he
    rcases he with he | ⟨l, ⟨k, rfl⟩, he⟩
    · exact ih0 _ e he
    · exact ih k _ e he
  | shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ih0 ih =>
    intro e he
    simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn,
      List.mem_map] at he
    rcases he with (he | ⟨h, hh, rfl⟩) | ⟨l, ⟨k, rfl⟩, he⟩
    · exact ih0 _ e he
    · exact ⟨z0, z0', pfMt_mem val _ h hh⟩
    · exact ih k _ e he

/-! ### Positions -/

/-- A tail of a position that does not start with `2`. -/
def Tl (s : List ℕ) : Prop := ∀ c r, s = c :: r → c ≤ 1

/-- `q` is `r` or lies strictly inside the node at `r` (so it continues with `0` or `1`). -/
def Un (r q : List ℕ) : Prop := ∃ s, q = r ++ s ∧ Tl s

theorem pfUn_refl (r : List ℕ) : Un r r := ⟨[], by simp, fun c r h => by simp at h⟩

theorem pfUn_child {p : List ℕ} {b : ℕ} (hb : b ≤ 1) {t q : List ℕ} (h : Un (p ++ b :: t) q) :
    Un p q := by
  obtain ⟨s, rfl, _⟩ := h
  exact ⟨b :: (t ++ s), by simp, fun c r h => by
    simp only [List.cons.injEq] at h; omega⟩

theorem pfUn_ne {p : List ℕ} {b : ℕ} {t : List ℕ} (h : Un (p ++ b :: t) p) : False := by
  obtain ⟨s, hs, _⟩ := h
  have := congrArg List.length hs
  simp at this

theorem pfUn_head {p : List ℕ} {b : ℕ} {t q : List ℕ} (h : Un (p ++ b :: t) q) :
    ∃ s, q = p ++ b :: s := by
  obtain ⟨s, rfl, _⟩ := h
  exact ⟨t ++ s, by simp⟩

theorem pfUn_disj {p : List ℕ} {b b' : ℕ} {t t' q : List ℕ} (h : Un (p ++ b :: t) q)
    (h' : Un (p ++ b' :: t') q) (hne : b ≠ b') : False := by
  obtain ⟨s, hs⟩ := pfUn_head h
  obtain ⟨s', hs'⟩ := pfUn_head h'
  have := List.append_cancel_left (hs.symm.trans hs')
  exact hne (List.cons.inj this).1

theorem pfRep2 {k k' : ℕ} {s s' : List ℕ} (hs : Tl s) (hs' : Tl s')
    (h : List.replicate k 2 ++ s = List.replicate k' 2 ++ s') : k = k' := by
  induction k generalizing k' with
  | zero =>
    cases k' with
    | zero => rfl
    | succ k' =>
      simp only [List.replicate, List.nil_append, List.cons_append] at h
      have := hs 2 _ h
      omega
  | succ k ih =>
    cases k' with
    | zero =>
      simp only [List.replicate, List.nil_append, List.cons_append] at h
      have := hs' 2 _ h.symm
      omega
    | succ k' =>
      simp only [List.replicate, List.cons_append, List.cons.injEq, true_and] at h
      exact congrArg Nat.succ (ih h)

theorem pfRep1 {k k' : ℕ} {s s' : List ℕ}
    (h : List.replicate k 1 ++ 0 :: s = List.replicate k' 1 ++ 0 :: s') : k = k' := by
  induction k generalizing k' with
  | zero =>
    cases k' with
    | zero => rfl
    | succ k' =>
      simp only [List.replicate, List.nil_append, List.cons_append, List.cons.injEq] at h
      omega
  | succ k ih =>
    cases k' with
    | zero =>
      simp only [List.replicate, List.nil_append, List.cons_append, List.cons.injEq] at h
      omega
    | succ k' =>
      simp only [List.replicate, List.cons_append, List.cons.injEq, true_and] at h
      exact congrArg Nat.succ (ih h)

/-- Two siblings in the rest chain (child `2`) have incomparable subtrees. -/
theorem pfUn_rest {p : List ℕ} {k k' : ℕ} {q : List ℕ}
    (h : Un (p ++ 1 :: List.replicate k 2) q) (h' : Un (p ++ 1 :: List.replicate k' 2) q) :
    k = k' := by
  obtain ⟨s, hs, ts⟩ := h
  obtain ⟨s', hs', ts'⟩ := h'
  have := List.append_cancel_left (hs.symm.trans hs'
    |> fun e => by simpa only [List.append_assoc, List.cons_append] using e)
  exact pfRep2 ts ts' (List.cons.inj this).2

/-- Two connectors have incomparable subtrees. -/
theorem pfUn_conn {p : List ℕ} {k k' : ℕ} {q : List ℕ}
    (h : Un (p ++ 1 :: (List.replicate k 1 ++ [0])) q)
    (h' : Un (p ++ 1 :: (List.replicate k' 1 ++ [0])) q) : k = k' := by
  obtain ⟨s, hs, ts⟩ := h
  obtain ⟨s', hs', ts'⟩ := h'
  have := List.append_cancel_left (hs.symm.trans hs'
    |> fun e => by simpa only [List.append_assoc, List.cons_append] using e)
  exact pfRep1 (s := s) (s' := s') (by simpa using (List.cons.inj this).2)

theorem pfTagP_under (pa : ℕ → Config L) (val : KRow → ℝ) (a : CLEx L) (p : List ℕ) :
    ∀ e ∈ tagP pa val a p, Un p e.1 := by
  induction a generalizing p with
  | opq e => simp [tagP]
  | un k S z z' a ih =>
    intro e he
    cases k with
    | shell σ c κ n cn =>
      simp only [tagP, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨h, hh, rfl⟩
      · exact pfUn_child (b := 0) (by norm_num) (ih _ e he)
      · exact pfUn_refl _
    | pinch => exact pfUn_child (b := 0) (by norm_num) (ih _ e (by simpa [tagP, ukOff] using he))
    | offd => exact pfUn_child (b := 0) (by norm_num) (ih _ e (by simpa [tagP, ukOff] using he))
    | conj T => simpa [tagP, ukOff] using ih _ e (by simpa [tagP, ukOff] using he)
    | note m => simpa [tagP, ukOff] using ih _ e (by simpa [tagP, ukOff] using he)
  | word c S0 z0 z0' a0 m S z z' as ih0 ih =>
    intro e he
    simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn] at he
    rcases he with he | ⟨l, ⟨k, rfl⟩, he⟩
    · exact pfUn_child (b := 0) (by norm_num) (ih0 _ e he)
    · exact pfUn_child (b := 1) (by norm_num) (ih k _ e he)
  | shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ih0 ih =>
    intro e he
    simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn,
      List.mem_map] at he
    rcases he with (he | ⟨h, hh, rfl⟩) | ⟨l, ⟨k, rfl⟩, he⟩
    · exact pfUn_child (b := 0) (by norm_num) (ih0 _ e he)
    · exact pfUn_refl _
    · exact pfUn_child (b := 1) (by norm_num) (ih k _ e he)

/-! ### Counting entries at one position -/

theorem pfCard_fin {α : Type _} (l : List α) (Q : α → Prop) :
    (Finset.univ.filter fun v : Fin l.length => Q (l.get v)).card =
      l.countP (fun a => decide (Q a)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Fin.univ_succ, Finset.filter_cons, List.countP_cons, ← ih]
    by_cases ha : Q a
    · simp [ha, Finset.filter_map, Finset.card_map]
    · simp [ha, Finset.filter_map, Finset.card_map]

/-- **Generic counting**: at most `3` entries per position and no three distinct positions among the entries
satisfying `R` give at most `6` entries satisfying `R`. -/
theorem pfCount_le {α β : Type _} (l : List α) (pos : α → β) (R : α → Prop)
    (hc : ∀ q, l.countP (fun a => decide (pos a = q)) ≤ 3)
    (h2 : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, R a → R b → R c → pos a ≠ pos b → pos a ≠ pos c →
      pos b ≠ pos c → False) :
    l.countP (fun a => decide (R a)) ≤ 6 := by
  rw [← pfCard_fin]
  set S := Finset.univ.filter fun v : Fin l.length => R (l.get v) with hS
  have hfib : ∀ a ∈ S.image (fun v => pos (l.get v)),
      (S.filter fun x => pos (l.get x) = a).card ≤ 3 := by
    intro a _
    calc (S.filter fun x => pos (l.get x) = a).card
        ≤ (Finset.univ.filter fun v : Fin l.length => pos (l.get v) = a).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.2
      _ = l.countP (fun x => decide (pos x = a)) := pfCard_fin l (fun x => pos x = a)
      _ ≤ 3 := hc a
  have h1 := Finset.card_le_mul_card_image S 3 hfib
  have himg : (S.image (fun v => pos (l.get v))).card ≤ 2 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hlt
    simp only [Finset.mem_image, hS, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    obtain ⟨z, hz, rfl⟩ := hc'
    exact h2 _ (List.get_mem _ _) _ (List.get_mem _ _) _ (List.get_mem _ _) hx hy hz hab hac hbc
  omega

theorem pfCnt_un (pa : ℕ → Config L) (val : KRow → ℝ) (a : CLEx L) (r q : List ℕ)
    (h : (tagP pa val a r).countP (fun e => decide (e.1 = q)) ≠ 0) : Un r q := by
  obtain ⟨e, he, hq⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero h)
  simp only [decide_eq_true_eq] at hq
  rw [← hq]; exact pfTagP_under pa val a r e he

theorem pfCountFlat {α : Type} {m : ℕ} (f : Fin m → List α) (P : α → Bool) :
    (List.ofFn f).flatten.countP P = (List.ofFn fun k => (f k).countP P).sum := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.ofFn_succ, List.countP_append, ih (fun k => f k.succ)]

theorem pfThree {n : ℕ} (c0 : ℕ) (f : Fin n → ℕ) (h0 : c0 ≤ 3) (hf : ∀ k, f k ≤ 3)
    (hz : c0 ≠ 0 → ∀ k, f k = 0) (hu : ∀ k k', f k ≠ 0 → f k' ≠ 0 → k = k') :
    c0 + (List.ofFn f).sum ≤ 3 := by
  rw [List.sum_ofFn]
  by_cases hc : c0 = 0
  · by_cases hk : ∃ k, f k ≠ 0
    · obtain ⟨k, hk⟩ := hk
      rw [Finset.sum_eq_single k (fun k' _ hk' => by
        by_contra hne; exact hk' (hu k' k hne hk)) (by simp)]
      have := hf k; omega
    · have hk0 : ∀ k, f k = 0 := fun k => by by_contra h; exact hk ⟨k, h⟩
      simp [hk0]; omega
  · rw [Finset.sum_eq_zero (fun k _ => hz hc k)]; omega

theorem pfEm_len (σ : SInfo L) (pa : ℕ → Config L) (val : KRow → ℝ) (z z' : Config L) (p : List ℕ)
    (hw : ∀ e ∈ (mtrans val (krows σ pa z z')).map (fun h => (p, σ, h)), e.2.1.wins.length ≤ 3) :
    ((mtrans val (krows σ pa z z')).map (fun h => (p, σ, h))).length ≤ 3 := by
  rcases hne : mtrans val (krows σ pa z z') with _ | ⟨h0, t⟩
  · simp
  · have h1 := hw (p, σ, h0) (by simp [hne])
    have h2 := pfMt_len val (krows σ pa z z') (by simpa [krows] using h1)
    rw [hne] at h2
    simpa using h2

theorem pfTagP_cnt (pa : ℕ → Config L) (val : KRow → ℝ) (a : CLEx L) (p : List ℕ) :
    (∀ e ∈ tagP pa val a p, e.2.1.wins.length ≤ 3) → ∀ q : List ℕ,
      (tagP pa val a p).countP (fun e => decide (e.1 = q)) ≤ 3 := by
  induction a generalizing p with
  | opq e => intro _ q; simp [tagP]
  | un k S z z' a ih =>
    intro hw q
    cases k with
    | shell σ c κ n cn =>
      simp only [tagP, List.mem_append] at hw
      simp only [tagP, List.countP_append]
      by_cases hq : q = p
      · subst hq
        rw [List.countP_eq_zero.mpr (fun e he => by
          have := pfTagP_under pa val a _ e he
          intro h
          simp only [decide_eq_true_eq] at h
          rw [h] at this
          exact pfUn_ne (b := 0) (t := []) this)]
        have := pfEm_len σ pa val z z' q (fun e he => hw e (Or.inr he))
        have : List.countP (fun e : List ℕ × SInfo L × KRow => decide (e.1 = q))
          ((mtrans val (krows σ pa z z')).map (fun h => (q, σ, h))) ≤
          ((mtrans val (krows σ pa z z')).map (fun h => (q, σ, h))).length := List.countP_le_length
        omega
      · have hz : List.countP (fun e : List ℕ × SInfo L × KRow => decide (e.1 = q))
            ((mtrans val (krows σ pa z z')).map (fun h => (p, σ, h))) = 0 :=
          List.countP_eq_zero.mpr (fun e he => by
            simp only [List.mem_map] at he
            obtain ⟨h, _, rfl⟩ := he
            simpa using fun h => hq h.symm)
        rw [hz]
        have := ih _ (fun e he => hw e (Or.inl he)) q
        omega
    | pinch => simpa [tagP, ukOff] using ih _ (by simpa [tagP, ukOff] using hw) q
    | offd => simpa [tagP, ukOff] using ih _ (by simpa [tagP, ukOff] using hw) q
    | conj T => simpa [tagP, ukOff] using ih _ (by simpa [tagP, ukOff] using hw) q
    | note m => simpa [tagP, ukOff] using ih _ (by simpa [tagP, ukOff] using hw) q
  | word c S0 z0 z0' a0 m S z z' as ih0 ih =>
    intro hw q
    simp only [tagP, List.countP_append, pfCountFlat]
    simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn] at hw
    refine pfThree _ _ (ih0 _ (fun e he => hw e (Or.inl he)) q)
      (fun k => ih k _ (fun e he => hw e (Or.inr ⟨_, ⟨k, rfl⟩, he⟩)) q) ?_ ?_
    · intro hc k
      by_contra hk
      exact pfUn_disj (b := 0) (b' := 1) (pfCnt_un _ _ _ _ _ hc) (pfCnt_un _ _ _ _ _ hk) (by norm_num)
    · intro k k' hk hk'
      exact Fin.ext (pfUn_rest (pfCnt_un _ _ _ _ _ hk) (pfCnt_un _ _ _ _ _ hk'))
  | shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ih0 ih =>
    intro hw q
    simp only [tagP, List.countP_append, pfCountFlat]
    simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn] at hw
    have hem := pfEm_len σ pa val z0 z0' p (fun e he => hw e (Or.inl (Or.inr he)))
    have hemc : List.countP (fun e : List ℕ × SInfo L × KRow => decide (e.1 = q))
        ((mtrans val (krows σ pa z0 z0')).map (fun h => (p, σ, h))) ≤ 3 :=
      List.countP_le_length.trans hem
    have ha0 := ih0 (p ++ [0]) (fun e he => hw e (Or.inl (Or.inl he))) q
    have hc0 : (tagP pa val a0 (p ++ [0])).countP (fun e => decide (e.1 = q)) +
        List.countP (fun e : List ℕ × SInfo L × KRow => decide (e.1 = q))
          ((mtrans val (krows σ pa z0 z0')).map (fun h => (p, σ, h))) ≤ 3 := by
      by_cases hq : q = p
      · subst hq
        have : (tagP pa val a0 (q ++ [0])).countP (fun e => decide (e.1 = q)) = 0 := by
          by_contra h
          exact pfUn_ne (b := 0) (t := []) (pfCnt_un _ _ _ _ _ h)
        omega
      · have hz : List.countP (fun e : List ℕ × SInfo L × KRow => decide (e.1 = q))
            ((mtrans val (krows σ pa z0 z0')).map (fun h => (p, σ, h))) = 0 :=
          List.countP_eq_zero.mpr (fun e he => by
            simp only [List.mem_map] at he
            obtain ⟨h, _, rfl⟩ := he
            simpa using fun h => hq h.symm)
        omega
    refine pfThree _ _ hc0
      (fun k => ih k _ (fun e he => hw e (Or.inr ⟨_, ⟨k, rfl⟩, he⟩)) q) ?_ ?_
    · intro hc k
      by_contra hk
      have hk' := pfCnt_un _ _ _ _ _ hk
      by_cases h0 : (tagP pa val a0 (p ++ [0])).countP (fun e => decide (e.1 = q)) = 0
      · have h1 : List.countP (fun e : List ℕ × SInfo L × KRow => decide (e.1 = q))
            ((mtrans val (krows σ pa z0 z0')).map (fun h => (p, σ, h))) ≠ 0 := by omega
        obtain ⟨e, he, hq⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero h1)
        simp only [List.mem_map] at he
        obtain ⟨h, _, rfl⟩ := he
        simp only [decide_eq_true_eq] at hq
        rw [hq] at hk'
        exact pfUn_ne hk'
      · exact pfUn_disj (b := 0) (b' := 1) (pfCnt_un _ _ _ _ _ h0) hk' (by norm_num)
    · intro k k' hk hk'
      exact Fin.ext (pfUn_conn (pfCnt_un _ _ _ _ _ hk) (pfCnt_un _ _ _ _ _ hk'))

end Pure

/-! ## 2. `ClockPlyR` from L6c and L6d -/

section Main
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}

/-- **`ClockPlyR` from L6c and L6d** (≤ 2 positions per clock by L6c and L6d (ii), ≤ 3 rows per position). -/
theorem clockPly_of_cd (hC : L6cStmt Crec P γ) (hD : L6dStmt Crec P γ) : ClockPlyStmt Crec P γ := by
  intro hγ L ω j i t hf τ hτ hne u c
  have hc := hC hγ L ω j i t hf τ hτ hne
  have hd := hD hγ L ω j i t hf τ hτ hne
  have hmap : (tagPF (F3q Crec P) γ ω τ).map Prod.snd = tagF (F := F3q Crec P) (γ := γ) ω τ :=
    pfTagP_map_snd _ _ τ []
  have h0 := pfCard_fin (tagF (F := F3q Crec P) (γ := γ) ω τ)
    (fun x => rootInfo τ ≠ some x.1 ∧ ¬ zsStop (F3q Crec P) γ (2 / 3) L ω j i t τ x.1 ∧ x.2.t = c ∧
      ProjHull (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i)
        x.1 u)
  suffices h : List.countP (fun x => @decide (rootInfo τ ≠ some x.1 ∧
      ¬ zsStop (F3q Crec P) γ (2 / 3) L ω j i t τ x.1 ∧ x.2.t = c ∧
      ProjHull (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i)
        x.1 u) (Classical.propDecidable _)) (tagF (F := F3q Crec P) (γ := γ) ω τ) ≤ 6 by
    convert h0.trans_le h
  rw [← hmap, List.countP_map]
  refine pfCount_le (tagPF (F3q Crec P) γ ω τ) (fun e => e.1)
    (fun e => rootInfo τ ≠ some e.2.1 ∧
      ¬ zsStop (F3q Crec P) γ (2 / 3) L ω j i t τ e.2.1 ∧ e.2.2.t = c ∧
      ProjHull (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i)
        e.2.1 u) ?_ ?_
  · intro q
    convert pfTagP_cnt _ _ τ [] hd.1 q
  · intro e₁ h₁ e₂ h₂ e₃ h₃ r₁ r₂ r₃ n12 n13 n23
    have hcl : ∀ e ∈ tagPF (F3q Crec P) γ ω τ, e.2.2.t = e.2.1.clock := pfTagP_clock _ _ τ []
    have k1 := hcl _ h₁
    have k2 := hcl _ h₂
    have k3 := hcl _ h₃
    have := hc u e₁ e₂ e₃ h₁ h₂ h₃ n12 n13 n23 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨r₁.1, r₁.2.1, r₁.2.2.2⟩
      · exact ⟨r₂.1, r₂.2.1, r₂.2.2.2⟩
      · exact ⟨r₃.1, r₃.2.1, r₃.2.2.2⟩)
    have c1 := r₁.2.2.1
    have c2 := r₂.2.2.1
    have c3 := r₃.2.2.1
    rcases this with h | h | h | h | h | h
    · have := hd.2 _ h₁ _ h₂ h; omega
    · have := hd.2 _ h₂ _ h₁ h; omega
    · have := hd.2 _ h₁ _ h₃ h; omega
    · have := hd.2 _ h₃ _ h₁ h; omega
    · have := hd.2 _ h₂ _ h₃ h; omega
    · have := hd.2 _ h₃ _ h₂ h; omega

/-! ## 3. `PointPlyR` from `ClockPlyR` and L6a -/

/-- **At most three consecutive clocks per dyadic bin** (pure): the bracket `a_{t+1} ≤ g < a_{t+2}` with
`g ∈ [X, 2X)` and `17 a_k ≤ 10 a_{k'}` for `k < k'`. -/
theorem pfSpread (a : ℕ → ℕ) (hr : ∀ k k', k < k' → 17 * a k ≤ 10 * a k') {X t1 t2 g1 g2 : ℕ}
    (h1 : g1 < a (t1 + 1)) (hg1 : X ≤ g1) (h2 : a t2 ≤ g2) (hg2 : g2 < 2 * X) : t2 ≤ t1 + 2 := by
  by_contra hlt
  push Not at hlt
  have r1 := hr (t1 + 1) (t1 + 2) (by omega)
  have r2 := hr (t1 + 2) (t1 + 3) (by omega)
  have r3 : a (t1 + 3) ≤ a t2 := by
    rcases Nat.eq_or_lt_of_le (show t1 + 3 ≤ t2 by omega) with h | h
    · rw [h]
    · have := hr (t1 + 3) t2 h
      omega
  omega

/-- **`PointPlyR` from `ClockPlyR` and L6a**: at most `3` clocks per dyadic grade bin, `6` rows per clock. -/
theorem pointPly_of {KA p' : ℝ} (hCl : ClockPlyStmt Crec P γ) (hA : L6aStmt Crec P γ KA p') :
    PointPlyStmt Crec P γ := by
  intro hγ L ω j i t hf τ hτ hne u b
  have hcl := hCl hγ L ω j i t hf τ hτ hne u
  have hbr := hA hγ (zsQ Crec P γ) (zsQ Crec P γ) L ω j i t hf τ hτ hne
  set tl := tagF (F := F3q Crec P) (γ := γ) ω τ with htl
  set S := Finset.univ.filter fun v : Fin tl.length =>
    rootInfo τ ≠ some (tl.get v).1 ∧
      ¬ zsStop (F3q Crec P) γ (2 / 3) L ω j i t τ (tl.get v).1 ∧
      Nat.log 2 (tl.get v).1.grade = b ∧
      ProjHull (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i)
        (tl.get v).1 u with hS
  -- the bracket in terms of `aF`
  have hbracket : ∀ v ∈ S, 2 ^ b ≤ (tl.get v).1.grade ∧ (tl.get v).1.grade < 2 ^ (b + 1) ∧
      QPPiv9b.aF P QUConst.qStar (tl.get v).2.t ≤ (tl.get v).1.grade ∧
      (tl.get v).1.grade < QPPiv9b.aF P QUConst.qStar ((tl.get v).2.t + 1) := by
    intro v hv
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hr, _, hlog, _⟩ := hv
    have h := hbr _ (List.get_mem _ _) hr
    have hpos : 0 < (tl.get v).1.grade :=
      lt_of_lt_of_le (QPPiv9b.aF_pos (P := P) (q := QUConst.qStar) (tl.get v).2.t) h.1
    refine ⟨?_, ?_, h.1, h.2.1⟩
    · rw [← hlog]; exact Nat.pow_log_le_self 2 hpos.ne'
    · rw [← hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hratio : ∀ k k', k < k' → 17 * QPPiv9b.aF P QUConst.qStar k ≤
      10 * QPPiv9b.aF P QUConst.qStar k' := fun k k' h => QPPiv9b.aF_ratio k' k h
  have himg : (S.image fun v => (tl.get v).2.t).card ≤ 3 := by
    rcases (S.image fun v => (tl.get v).2.t).eq_empty_or_nonempty with he | hne'
    · rw [he]; simp
    · set m := (S.image fun v => (tl.get v).2.t).min' hne' with hm
      have hsub : (S.image fun v => (tl.get v).2.t) ⊆ Finset.Icc m (m + 2) := by
        intro t ht
        refine Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ ht, ?_⟩
        have hmm : m ∈ S.image fun v => (tl.get v).2.t := Finset.min'_mem _ _
        obtain ⟨v1, hv1, e1⟩ := Finset.mem_image.mp hmm
        obtain ⟨v2, hv2, e2⟩ := Finset.mem_image.mp ht
        obtain ⟨a1, a2, a3, a4⟩ := hbracket v1 hv1
        obtain ⟨b1, b2, b3, b4⟩ := hbracket v2 hv2
        rw [e1] at a3 a4
        rw [e2] at b3 b4
        exact pfSpread (QPPiv9b.aF P QUConst.qStar) hratio a4 a1 b3 (by rw [pow_succ] at b2; omega)
      calc _ ≤ (Finset.Icc m (m + 2)).card := Finset.card_le_card hsub
        _ = 3 := by simp only [Nat.card_Icc]; omega
  have hfib : ∀ c ∈ S.image (fun v => (tl.get v).2.t), (S.filter fun x => (tl.get x).2.t = c).card ≤ 6 := by
    intro c _
    refine le_trans (Finset.card_le_card ?_) (hcl c)
    intro v hv
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨hv.1.1, hv.1.2.1, hv.2, hv.1.2.2.2⟩
  have h1 := Finset.card_le_mul_card_image S 6 hfib
  calc S.card ≤ 6 * (S.image fun v => (tl.get v).2.t).card := h1
    _ ≤ 6 * 3 := Nat.mul_le_mul_left _ himg
    _ = 18 := by norm_num

end Main

end QRL6F
