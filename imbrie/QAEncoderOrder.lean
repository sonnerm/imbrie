import imbrie.QAEncoderThread
import imbrie.QREBAnc

/-! # Product order and the physical label at a word

Each commutator chooses whether to append or prepend its next factor.
At every site, the incoming configuration for any one factor agrees with
the net changes of the earlier factors. This equality persists when the
encoder visits the factors in its own order, on the sites of their reach.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Thread
variable {L n : ℕ}

def Prior (sd : ℕ → Bool) (i j : Fin n) : Prop := i ≠ j ∧ QPBXEncF.pbF sd i.val j.val = true

structure History (R : Fin n → Route L) (I : Finset (Fin n)) (u v : Config L)
    (sd : ℕ → Bool) (a b : Fin n → Config L) : Prop where
  step : ∀ i ∈ I, R i (a i) (b i)
  before : ∀ i ∈ I, u + (∑ j ∈ I, if Prior sd j i then b j - a j else 0) = a i
  after : u + (∑ j ∈ I, (b j - a j)) = v

def Scheduled (R : Fin n → Route L) (I : Finset (Fin n)) (u v : Config L) : Prop :=
  ∃ sd a b, History R I u v sd a b

variable {R : Fin n → Route L} {I : Finset (Fin n)} {u v : Config L}

private theorem single (R : Fin n → Route L) {i : Fin n} (h : R i u v) :
    Scheduled R {i} u v := by
  refine ⟨fun _ => false, fun _ => u, fun _ => v, ?_, ?_, ?_⟩
  · simpa using h
  · simp [Prior]
  · rw [sum_singleton]
    abel

private theorem head_last {i j : Fin n} (sd : ℕ → Bool) (h : j < i) :
    QPBXEncF.pbF sd i.val j.val = sd i.val ∧ QPBXEncF.pbF sd j.val i.val = !sd i.val := by
  have hj : j.val < i.val := h
  have hi : i.val ≠ 0 := by omega
  by_cases h0 : j.val = 0
  · simp [QPBXEncF.pbF, h0, hi]
  · cases hs : sd i.val <;> cases ht : sd j.val <;>
      simp [QPBXEncF.pbF, h0, hi, hs, ht, hj, Nat.not_lt.mpr hj.le]

private theorem extend (h : Scheduled R I u v) (i : Fin n) (hi : ∀ j ∈ I, j < i)
    (g : Bool) (x y : Config L) (hr : R i x y) (hm : if g then y = u else x = v) :
    Scheduled R (insert i I) (if g then x else u) (if g then v else y) := by
  obtain ⟨sd,a,b,h⟩ := h
  let sd' := Function.update sd i.val g
  let c := Function.update a i x
  let d := Function.update b i y
  have hn : i ∉ I := fun ha => (hi i ha).false
  have hc (j) (hj : j ∈ I) : c j = a j := Function.update_of_ne (hi j hj).ne _ _
  have hd (j) (hj : j ∈ I) : d j = b j := Function.update_of_ne (hi j hj).ne _ _
  have hs (j) (hj : j ∈ I) : sd' j.val = sd j.val :=
    Function.update_of_ne (show j.val ≠ i.val from (hi j hj).ne ∘ Fin.ext) _ _
  have hall : ∑ j ∈ I, (d j - c j) = ∑ j ∈ I, (b j - a j) :=
    sum_congr rfl fun j hj => by rw [hc j hj, hd j hj]
  have hbefore (k) (hk : k ∈ I) : (∑ j ∈ I, if Prior sd' j k then d j - c j else 0) =
      ∑ j ∈ I, if Prior sd j k then b j - a j else 0 :=
    sum_congr rfl fun j hj => by
      have hp : Prior sd' j k ↔ Prior sd j k := by simp only [Prior, QPBXEncF.pbF, hs k hk, hs j hj]
      rw [hc j hj, hd j hj]
      exact if_congr hp rfl rfl
  have hnew : (∑ j ∈ I, if Prior sd' j i then d j - c j else 0) =
      if g then 0 else ∑ j ∈ I, (b j - a j) := by
    cases hg : g
    · apply sum_congr rfl
      intro j hj
      have hp := (head_last sd' (hi j hj)).2
      simp [Prior, (hi j hj).ne, hp, show sd' i.val = false by simp [sd', hg], hd j hj, hc j hj]
    · apply sum_eq_zero
      intro j hj
      have hp := (head_last sd' (hi j hj)).2
      simp [Prior, hp, show sd' i.val = true by simp [sd', hg]]
  have he := h.after
  refine ⟨sd', c, d, ?_, ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa [c,d] using hr
    · rw [hc _ hj, hd _ hj]
      exact h.step _ hj
  · intro j hj
    rw [sum_insert hn]
    rcases mem_insert.mp hj with rfl | hj
    · rw [hnew]
      cases g
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm
        simpa [Prior, c, hm] using he
      · simp [Prior, c]
    · rw [hbefore _ hj, hc _ hj]
      have hp := (head_last sd' (hi j hj)).1
      have ha := h.before j hj
      have hsd : sd' i.val = g := Function.update_self _ _ _
      have hpr : Prior sd' i j ↔ g = true := by simp [Prior, (hi j hj).ne', hp, hsd]
      simp only [hpr, d, c, Function.update_self]
      cases g
      · simpa using ha
      · simp only [↓reduceIte] at hm ⊢
        rw [← add_assoc, add_comm x, sub_add_cancel, hm]
        exact ha
  · rw [sum_insert hn, hall]
    simp only [d, c, Function.update_self]
    cases g
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
      rw [hm, ← he]
      abel
    · simp only [↓reduceIte] at hm ⊢
      rw [← add_assoc, add_comm x, sub_add_cancel, hm, he]

private theorem schedule {m : ℕ} {S : Route L}
    (f : Fin m → Fin n) (hmono : StrictMono f)
    (hi : ∀ i ∈ I, ∀ k, i < f k) (hs : ∀ u v, S u v → Scheduled R I u v)
    (h : (List.ofFn fun k => R (f k)).foldl (fun r b => Sides b r) S u v) :
    Scheduled R (I ∪ univ.image f) u v := by
  induction m generalizing I S with
  | zero => simpa using hs u v (by simpa using h)
  | succ m ih =>
    rw [List.ofFn_succ, List.foldl_cons] at h
    have he : I ∪ univ.image f = insert (f 0) I ∪ univ.image (fun i : Fin m => f i.succ) := by
      ext x
      simp [Fin.exists_fin_succ]
      tauto
    rw [he]
    refine ih (fun i => f i.succ) (fun _ _ h => hmono (Fin.succ_lt_succ_iff.mpr h)) ?_ ?_ h
    · intro i h k
      rcases mem_insert.mp h with rfl | h
      · exact hmono (Fin.succ_pos _)
      · exact hi i h _
    · intro x y h
      rcases h with ⟨w,hx,hy⟩ | ⟨w,hx,hy⟩
      · exact extend (hs _ _ hy) (f 0) (fun i h => hi i h 0) true x w hx rfl
      · exact extend (hs _ _ hx) (f 0) (fun i h => hi i h 0) false w y hy rfl

/-- Every word path admits a choice of side bits with the exact
configurations at the input and output of each factor. -/
theorem word_schedule {m : ℕ} (seed : Route L) (T : Fin m → Route L)
    (h : (List.ofFn T).foldl (fun r b => Sides b r) seed u v) :
    Scheduled (Fin.cases seed T) univ u v := by
  let R : Fin (m+1) → Route L := Fin.cases seed T
  have he : ({0} : Finset (Fin (m+1))) ∪ univ.image Fin.succ = univ := by
    ext x
    cases x using Fin.cases <;> simp
  rw [← he]
  exact schedule (R := R) (S := seed) Fin.succ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)
    (by simp) (fun _ _ hx => single R hx) h


/-- The encoder's order agrees with the product order on every contact. -/
private theorem prior_iff {m : ℕ} (sd : ℕ → Bool) (W : Fin (m+1) → Finset ℤ)
    (anc : Fin (m+1) → ℤ) {i j : Fin (m+1)} {z : ℤ} (hi : z ∈ W i) (hj : z ∈ W j) :
    let ks := QPBXEncF.topoF (QPBXEncFInj.edgeW sd W) anc
    Prior sd j i ↔ ks.idxOf j < ks.idxOf i := by
  intro ks
  obtain ⟨rk, hr⟩ := QREB.edgeW_rank sd W
  have before (x y : Fin (m+1)) (hx : z ∈ W x) (hy : z ∈ W y) (hne : x ≠ y)
      (he : QPBXEncF.pbF sd x.val y.val = true) : ks.idxOf x < ks.idxOf y := by
    apply QREBAnc.topoF_before _ anc rk hr
    simp only [QPBXEncFInj.edgeW, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hne, ⟨z, mem_inter.mpr ⟨hx, hy⟩⟩⟩, he⟩
  refine ⟨fun h => before j i hj hi h.1 h.2, fun h => ?_⟩
  have hn : j ≠ i := fun e => h.ne (congrArg ks.idxOf e)
  refine ⟨hn, ?_⟩
  by_contra hc
  have he := QREBAnc.pbF_antisymm sd i.val j.val (fun e => hn.symm (Fin.ext e))
  rw [Bool.eq_false_iff.mpr hc] at he
  exact h.not_ge (before i j hi hj hn.symm he).le

theorem History.visit {m : ℕ} {R : Fin (m+1) → Route L} {sd : ℕ → Bool}
    {a b : Fin (m+1) → Config L} (h : History R univ u v sd a b)
    (W : Fin (m+1) → Finset ℤ) (anc : Fin (m+1) → ℤ)
    (i : Fin (m+1)) (x : Fin L) (hx : (x.val : ℤ) ∈ W i)
    (hstay : ∀ j, (x.val : ℤ) ∉ W j → b j x = a j x) :
    let ks := QPBXEncF.topoF (QPBXEncFInj.edgeW sd W) anc
    (u + ∑ j, if ks.idxOf j < ks.idxOf i then b j - a j else 0) x = a i x := by
  intro ks
  have he := congrFun (h.before i (mem_univ i)) x
  simp only [Pi.add_apply, Finset.sum_apply] at he ⊢
  refine Eq.trans (congrArg (u x + ·) ?_) he
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : (x.val : ℤ) ∈ W j
  · have hl : Prior sd j i ↔ ks.idxOf j < ks.idxOf i := prior_iff sd W anc hx hj
    exact congrFun (if_congr hl.symm rfl rfl) x
  · split_ifs <;> simp [hstay j hj]

private theorem fixed_fold (x : Fin L) (S : Route L) (T : List (Route L))
    (hs : ∀ u v, S u v → u x = v x) (ht : ∀ b ∈ T, ∀ u v, b u v → u x = v x)
    (h : T.foldl (fun r b => Sides b r) S u v) : u x = v x := by
  induction T generalizing S with
  | nil => exact hs _ _ h
  | cons a t ih =>
    refine ih _ ?_ (fun b hb => ht _ (List.mem_cons_of_mem _ hb)) h
    intro u v hp
    rcases hp with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
    · exact (ht _ List.mem_cons_self _ _ h1).trans (hs _ _ h2)
    · exact (hs _ _ h1).trans (ht _ List.mem_cons_self _ _ h2)

private theorem entry_fixed {X : Op L} (h : Entry X u v) (x : Fin L)
    (hx : (x.val : ℤ) ∉ QPBXEncF.ndS X) : u x = v x := by
  by_contra hne
  exact hx (QPBXBitsGeo.mem_img'.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, u, v, h, hne⟩, rfl⟩)

/-- A path cannot change a tracked site outside the reach used by the
encoder, even inside a connector of a principal shell. -/
theorem fixed (U : Finset ℤ) (x : Fin L) (hx : (x.val : ℤ) ∈ U) :
    ∀ (a : QPBXTC.CLEx L) (u v : Config L), Path a u v →
      (x.val : ℤ) ∉ QPBXEncF.reachF U a.toL → u x = v x
  | .opq _, _, _, h, hn =>
    entry_fixed h x (fun hm => hn (mem_inter.mpr ⟨hx, hm⟩))
  | .un k S z z' a, u, v, h, hn => by
    have h0 : (x.val : ℤ) ∉ QPBXEncF.reachF U a.toL :=
      fun h' => hn (mem_union_left _ (mem_union_right _ h'))
    have hf : ∀ u v, Slot S z z' (Path a) u v → u x = v x :=
      fun u v h => fixed U x hx a u v h.2.2 h0
    cases k with
    | conj T =>
      have ht : (x.val : ℤ) ∉ QPBXEncF.ndS T :=
        fun h' => hn (mem_union_right _ (mem_inter.mpr ⟨hx,h'⟩))
      obtain ⟨a,b,h1,h2,h3⟩ := h
      exact (entry_fixed h1 x ht).trans ((hf _ _ h2).trans (entry_fixed h3 x ht).symm)
    | shell =>
      rcases h with h | h
      · exact hf _ _ h
      · exact (hf _ _ h).symm
    | _ => exact hf _ _ h
  | .word _ _ _ _ a _ _ _ _ as, u, v, h, hn => by
    rw [Path] at h
    refine fixed_fold x _ _ ?_ ?_ h
    · intro s t hs
      exact fixed U x hx a s t hs.2.2 (fun h' => hn (mem_union_left _ (mem_union_right _ h')))
    · intro b hb s t hs
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact fixed U x hx (as i) s t hs.2.2 fun h' =>
        hn (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ i,mem_union_right _ h'⟩))
  | .shell _ _ _ _ _ _ a _ _ _ _ _ _, u, v, h, hn => by
    have h0 : (x.val : ℤ) ∉ QPBXEncF.reachF U a.toL :=
      fun h' => hn (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_union_right _ h'))))
    rcases h with h | h
    · exact fixed U x hx a u v h.1.2.2 h0
    · exact (fixed U x hx a v u h.1.2.2 h0).symm

end QAEncoder.Thread
