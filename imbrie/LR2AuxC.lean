import imbrie.LR2AuxA
import imbrie.LR2AuxB
import imbrie.I1ZRoster
import imbrie.I1YRoster
import imbrie.I1ZDefs

/-! # LR2AuxC · the families of the restricted roster (item LR2)

Round LR, item LR2 (log `LR_LR2_log.md`). With a hull-closed test `v`, the ordinary family `ordFamR` of two
rosters with the same `v`-part are `v`-equivalent (`feq_ordFamR`); the origins of `yPrun` have the same
`v`-part of (creation stage, origin record) (`keys_yPrun`), and the family of an origin is a function
`famAt` of the creation stage, the origin record and the generators (`yPrun_fam`), `v`-equivalent at two
masks with the same `v`-part of the roster (`feq_famAt`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.LR.LR2

open I1ZRoster I1YRoster I1ZDefs

variable {L : ℕ}

section Fam
variable {v : RT L → Bool} (hv : HullOK v)

theorem filter_map_of {γ : Type} (g : γ → RT L) (w : γ → Bool) (hg : ∀ x, v (g x) = w x)
    (xs : List γ) : (xs.map g).filter v = (xs.filter w).map g := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  exact hg x

theorem feq_sigmaList (w w' : ℕ → List (RT L)) (f : ℕ → RT L → RT L) (hf : ∀ m x, v (f m x) = v x)
    (h : ∀ m, (w m).filter v = (w' m).filter v) :
    FEq (fun t => v t = true) (fun x : Σ m, Fin (w m).length => f x.1 ((w x.1).get x.2))
      (fun x : Σ m, Fin (w' m).length => f x.1 ((w' x.1).get x.2)) :=
  FEq.sigma (B := fun m => Fin (w m).length) (B' := fun m => Fin (w' m).length)
    (g := fun m j => f m ((w m).get j)) (g' := fun m j => f m ((w' m).get j)) fun m =>
    feq_list (f m) (f m) (w m) (w' m) (by
      rw [filter_map_of (f m) v (hf m), filter_map_of (f m) v (hf m), h m])

include hv

theorem layer_filter_eq {gs gs' : List (RT L)} (hg : gs.filter v = gs'.filter v) (xs : List (RT L))
    (m : ℕ) : (rLayer gs xs m).filter v = (rLayer gs' xs m).filter v := by
  rw [filter_layer hv, filter_layer hv, hg]

theorem down_layer {gs : List (RT L)} {y z : RT L} {m : ℕ} (hz : z ∈ rLayer gs [y] m)
    (h : v z = true) : v y = true := by
  have hz' : z ∈ (rLayer gs [y] m).filter v := List.mem_filter.mpr ⟨hz, h⟩
  rw [filter_layer hv] at hz'
  cases hy : v y
  · simp [hy, layer_nil] at hz'
  · rfl

theorem feq_rotate {F G : RFam L} (h : FEq (fun t => v t = true) F.term G.term) {gs gs' : List (RT L)}
    (hg : gs.filter v = gs'.filter v) :
    FEq (fun t => v t = true) (F.rotate gs).term (G.rotate gs').term :=
  FEq.bind (B := fun y => Σ m, Fin (rLayer gs [y] m).length)
    (B' := fun y => Σ m, Fin (rLayer gs' [y] m).length)
    (g := fun y z => rScale ((z.1.factorial : ℚ)⁻¹) ((rLayer gs [y] z.1).get z.2))
    (g' := fun y z => rScale ((z.1.factorial : ℚ)⁻¹) ((rLayer gs' [y] z.1).get z.2)) h
    (fun y => feq_sigmaList (fun m => rLayer gs [y] m) (fun m => rLayer gs' [y] m)
      (fun m => rScale ((m.factorial : ℚ)⁻¹)) (fun _ x => hv.sc _ x)
      fun m => layer_filter_eq hv hg [y] m)
    (fun y z hz => down_layer hv (List.get_mem _ _) (by rw [← hv.sc _ _]; exact hz))
    (fun y z hz => down_layer hv (List.get_mem _ _) (by rw [← hv.sc _ _]; exact hz))

theorem feq_integral {gs gs' : List (RT L)} (hg : gs.filter v = gs'.filter v) (x : RT L) :
    FEq (fun t => v t = true) (RFam.integral gs x).term (RFam.integral gs' x).term :=
  feq_sigmaList (fun m => rLayer gs [x] m) (fun m => rLayer gs' [x] m)
    (fun m => rScale ((((m + 1).factorial : ℕ) : ℚ)⁻¹)) (fun _ x => hv.sc _ x)
    fun m => layer_filter_eq hv hg [x] m

theorem feq_tRes (t : RTail L) :
    FEq (fun t => v t = true) (rTailFam t).term (rTailFam (tRes v t)).term := by
  induction t with
  | zero => exact FEq.rfl'
  | series w =>
    exact feq_sigmaList w (fun k => (w k).filter v) (fun _ x => x) (fun _ _ => rfl)
      fun m => (filter_idem v (w m)).symm
  | rotate gs t ih => exact feq_rotate hv ih (filter_idem v gs).symm
  | add t u iht ihu => exact FEq.sum iht ihu

/-- **The ordinary families of two rosters with the same `v`-part are `v`-equivalent.** -/
theorem feq_ordFamR {s s' : RState L} (h : rRes v s = rRes v s') :
    FEq (fun t => v t = true) (ordFamR s).term (ordFamR s').term := by
  have ht : tRes v s.tail = tRes v s'.tail := congrArg RState.tail h
  have hr : s.regular.filter v = s'.regular.filter v := congrArg RState.regular h
  refine FEq.sum (feq_list (fun x => x) (fun x => x) s.regular s'.regular (by simpa using hr)) ?_
  have h2 := (feq_tRes hv s'.tail).symm
  rw [← ht] at h2
  exact (feq_tRes hv s.tail).trans h2

end Fam

/-! ## The pending origins -/

/-- **The family of an origin** created at stage `b` with record `x`, at stage `k`. -/
def famAt (N : ℕ) (μ : ℤ → Bool) (o : ℤ) (L : ℕ) (b : ℕ) (x : RT L) : ℕ → RFam L
  | 0 => RFam.ofList [x]
  | k + 1 => if b = k + 1 then RFam.integral (yGens (k + 1) (yRun N μ o L k)) x
      else (famAt N μ o L b x k).rotate (yGens (k + 1) (yRun N μ o L k))

theorem yPrun_fam (N : ℕ) (μ : ℤ → Bool) (o : ℤ) (k : ℕ) :
    ∀ p ∈ yPrun N μ o L k, p.born ≤ k ∧ p.fam = famAt N μ o L p.born p.seed k := by
  induction k with
  | zero =>
    intro p hp
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨le_rfl, rfl⟩
  | succ k ih =>
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp h
      obtain ⟨hb, hf⟩ := ih p0 hp0
      refine ⟨show p0.born ≤ k + 1 by omega, ?_⟩
      show p0.fam.rotate _ = famAt N μ o L p0.born p0.seed (k + 1)
      have hne : ¬ p0.born = k + 1 := by omega
      simp only [famAt, hne, ↓reduceIte, hf]
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
      refine ⟨le_rfl, ?_⟩
      show RFam.integral _ x = famAt N μ o L (k + 1) x (k + 1)
      simp only [famAt, ↓reduceIte]

/-- The key of an origin: creation stage and origin record. -/
def okey (p : ROrig L) : ℕ × RT L := (p.born, p.seed)

section Orig
variable {v : RT L → Bool} (hv : HullOK v) (N : ℕ) {μ μ' : ℤ → Bool} {o : ℤ}
  (hm : ∀ x ∈ rLeaves L, v x = true → μ (o + x.visit.lo) = μ' (o + x.visit.lo))
include hv hm

theorem gens_filter (j k : ℕ) :
    (yGens j (yRun N μ o L k)).filter v = (yGens j (yRun N μ' o L k)).filter v := by
  rw [← yGens_rRes hv, ← yGens_rRes hv, rRes_yRun hv N hm k]

theorem feq_famAt (b : ℕ) (x : RT L) (k : ℕ) :
    FEq (fun t => v t = true) (famAt N μ o L b x k).term (famAt N μ' o L b x k).term := by
  induction k with
  | zero => exact FEq.rfl'
  | succ k ih =>
    by_cases hb : b = k + 1
    · have e : ∀ ν : ℤ → Bool, famAt N ν o L b x (k + 1) =
          RFam.integral (yGens (k + 1) (yRun N ν o L k)) x := fun ν => by simp [famAt, hb]
      rw [e, e]
      exact feq_integral hv (gens_filter hv N hm (k + 1) k) x
    · have e : ∀ ν : ℤ → Bool, famAt N ν o L b x (k + 1) =
          (famAt N ν o L b x k).rotate (yGens (k + 1) (yRun N ν o L k)) := fun ν => by simp [famAt, hb]
      rw [e, e]
      exact feq_rotate hv ih (gens_filter hv N hm (k + 1) k)

omit hv hm in
theorem keys_rPinit (μ : ℤ → Bool) (o : ℤ) :
    (rPinit μ o L).map okey = ((rLeaves L).filter fun x => !μ (o + x.visit.lo)).map fun x => (0, x) := by
  simp [rPinit, okey, Function.comp_def]

omit hv hm in
theorem keys_yPstep (j : ℕ) (s : RState L) (ps : List (ROrig L)) :
    (yPstep j s ps).map okey = ps.map okey ++ ((s.regular.filter (rSelect j)).map yOff).map fun x => (j, x) := by
  simp [yPstep, okey, Function.comp_def]

omit hv hm in
theorem filter_pair (j : ℕ) (l : List (RT L)) :
    (l.map fun x => (j, x)).filter (fun q : ℕ × RT L => v q.2) = (l.filter v).map fun x => (j, x) := by
  rw [List.filter_map]
  rfl

/-- **The origins of the two prefixes with origin record in `v` agree**, with their creation stages. -/
theorem keys_yPrun (k : ℕ) :
    ((yPrun N μ o L k).map okey).filter (fun q => v q.2) =
      ((yPrun N μ' o L k).map okey).filter (fun q => v q.2) := by
  induction k with
  | zero =>
    simp only [yPrun]
    rw [keys_rPinit, keys_rPinit, filter_pair, filter_pair, filter_comm, filter_comm _ v]
    congr 1
    apply List.filter_congr
    intro x hx
    rw [List.mem_filter] at hx
    rw [hm x hx.1 hx.2]
  | succ k ih =>
    have hr : (yRun N μ o L k).regular.filter v = (yRun N μ' o L k).regular.filter v :=
      congrArg RState.regular (rRes_yRun hv N hm k)
    simp only [yPrun]
    rw [keys_yPstep, keys_yPstep, List.filter_append, List.filter_append, ih, filter_pair, filter_pair,
      filter_yOff hv, filter_yOff hv, filter_comm, filter_comm _ v, hr]

end Orig

end PX.LR.LR2
