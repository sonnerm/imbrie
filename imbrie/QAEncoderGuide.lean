import imbrie.QAEncoderOrder

/-! # One physical path guide for a nonvanishing labelled term

The guide records the chosen product orders, both sides of each rotation,
the orientations of the principal slots and the jumps to the actual
connector reading points. A shell principal may need to be read in reverse.
In that case the product order inside its slot is reversed as well.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Thread
variable {L : ℕ}

def oriented (o : Bool) (A : Route L) : Route L :=
  if o then fun u v => A v u else A

def changeSet (u v : Config L) : Finset ℤ := QPBXT.img (univ.filter fun x => u x ≠ v x)

def child (g : QPBXEncF.Gd) (i : ℕ) : QPBXEncF.Gd :=
  ⟨fun p => g.ori (i :: p), fun p => g.side (i :: p),
    fun p => g.chI (i :: p), fun p => g.chO (i :: p)⟩

private def join (o s : Bool) (I O : Finset ℤ) (kids : ℕ → QPBXEncF.Gd) : QPBXEncF.Gd where
  ori := fun p => match p with | [] => o | i :: q => (kids i).ori q
  side := fun p => match p with | [] => s | i :: q => (kids i).side q
  chI := fun p => match p with | [] => I | i :: q => (kids i).chI q
  chO := fun p => match p with | [] => O | i :: q => (kids i).chO q

private def kids {m : ℕ} (sd : ℕ → Bool) (g : QPBXEncF.Gd) (f : Fin m → QPBXEncF.Gd) :
    ℕ → QPBXEncF.Gd
  | 0 => g
  | i+1 => if h : i < m then f ⟨i,h⟩ else join false (sd (i+1)) ∅ ∅ (fun _ => default)

private theorem kid {m : ℕ} (sd : ℕ → Bool) (g : QPBXEncF.Gd) (f : Fin m → QPBXEncF.Gd)
    (i : Fin m) :
    kids sd g f (i.val + 1) = f i := by simp [kids]

private theorem sides_of_kids {m : ℕ} (sd : ℕ → Bool) {g : QPBXEncF.Gd}
    {f : Fin m → QPBXEncF.Gd}
    (hg : g.side [] = sd 0) (hf : ∀ i, (f i).side [] = sd (i.val+1)) :
    (fun i => (kids sd g f i).side []) = sd := by
  funext i
  cases i with
  | zero => exact hg
  | succ i =>
    by_cases hi : i < m
    · simpa [kids, hi] using hf ⟨i, hi⟩
    · simp [kids, hi, join]

private theorem orient_sides (o : Bool) (A B : Route L) :
    oriented o (Sides A B) = Sides (oriented o A) (oriented o B) := by
  cases o
  · rfl
  · funext u v
    apply propext
    simp only [oriented, ↓reduceIte, Sides, Glue]
    exact ⟨fun h => h.elim (fun ⟨w,h1,h2⟩ => Or.inr ⟨w,h2,h1⟩)
        (fun ⟨w,h1,h2⟩ => Or.inl ⟨w,h2,h1⟩),
      fun h => h.elim (fun ⟨w,h1,h2⟩ => Or.inr ⟨w,h2,h1⟩)
        (fun ⟨w,h1,h2⟩ => Or.inl ⟨w,h2,h1⟩)⟩

private theorem orient_fold (o : Bool) (A : Route L) (T : List (Route L)) :
    oriented o (T.foldl (fun r b => Sides b r) A) =
      (T.map (oriented o)).foldl (fun r b => Sides b r) (oriented o A) := by
  induction T generalizing A with
  | nil => rfl
  | cons b t ih => simp only [List.foldl_cons, List.map_cons, ih, orient_sides]

private theorem unSlot {S : Finset (Fin L)} {z z' u v : Config L} {A : Route L} {o : Bool}
    (h : oriented o (Slot S z z' A) u v) : oriented o A u v := by
  cases o <;> exact h.2.2

def Unary (k : QPBXT.UKind L) (J : Finset ℤ) (o : Bool) (u v x y : Config L)
    (o' : Bool) (I O : Finset ℤ) : Prop :=
  match k with
  | .conj T => o' = o ∧ Entry T u x ∧ Entry T v y ∧ I = changeSet u x ∧ O = changeSet y v
  | .shell .. => x = u ∧ y = v ∧ I = J
  | _ => x = u ∧ y = v ∧ o' = o ∧ I = J

private theorem unary {k : QPBXT.UKind L} (J : Finset ℤ) {o : Bool} {u v : Config L}
    {A : Route L}
    (h : oriented o (Step k A) u v) :
    ∃ x y o' I O, Unary k J o u v x y o' I O ∧ oriented o' A x y := by
  cases k with
  | conj T =>
    cases o
    · obtain ⟨x, y, h1, h2, h3⟩ := h
      exact ⟨x, y, false, _, _, ⟨rfl,h1,h3,rfl,rfl⟩,h2⟩
    · obtain ⟨x, y, h1, h2, h3⟩ := h
      exact ⟨y, x, true, _, _, ⟨rfl,h3,h1,rfl,rfl⟩,h2⟩
  | shell =>
    have hh : A u v ∨ A v u := by
      cases o
      · exact h
      · exact Or.symm h
    rcases hh with ha | ha
    · exact ⟨u,v,false,J,∅,⟨rfl,rfl,rfl⟩,ha⟩
    · exact ⟨u,v,true,J,∅,⟨rfl,rfl,rfl⟩,ha⟩
  | _ => exact ⟨u,v,o,J,∅,⟨rfl,rfl,rfl,rfl⟩,h⟩

/-- The incoming jump is stored at a free header. An opaque connector
has no tracked slots, and a rotation uses its own header for its input.
On physical connectors the outer expression is either opaque or a note. -/
def Program : QPBXTC.CLEx L → Bool → Finset ℤ → QPBXEncF.Gd → Config L → Config L → Prop
  | .opq e, o, _, g, u, v =>
    oriented o (Entry (QPBXTC.CEx.ceval e)) u v ∧ g.chI [] = changeSet u v
  | .un k S z z' a, o, J, g, u, v =>
    ∃ x y, Unary k J o u v x y (g.ori []) (g.chI []) (g.chO []) ∧
      oriented (g.ori []) (Slot S z z' (Path a)) x y ∧
      Program a (g.ori []) ∅ (child g 0) x y
  | .word _ S₀ z₀ z₀' a m S z z' as, o, J, g, u, v =>
    let R : Fin (m+1) → Route L := Fin.cases (oriented o (Slot S₀ z₀ z₀' (Path a)))
      (fun i => oriented o (Slot (S i) (z i) (z' i) (Path (as i))))
    g.chI [] = J ∧ ∃ c d, History R univ u v (fun i => g.side [i]) c d ∧
      Program a o ∅ (child g 0) (c 0) (d 0) ∧
      ∀ i, Program (as i) o ∅ (child g (i.val+1)) (c i.succ) (d i.succ)
  | .shell _ _ _ S₀ z₀ z₀' a _ nums S z z' as, _, J, g, u, v =>
    let b := g.ori [0]
    g.chI [] = J ∧ oriented b (Slot S₀ z₀ z₀' (Path a)) u v ∧
      Program a b ∅ (child (child g 0) 0) u v ∧
      ∀ i, ∃ p ∈ nums i,
        let x := if g.side [i.val+1] then u else v
        let y := p.2 x
        Slot (S i) (z i) (z' i) (Path (as i)) y y ∧
          Program (as i) false (changeSet x y) (child g (i.val+1)) y y

private theorem choose_shell {o : Bool} {u v : Config L} {A : Route L} {m : ℕ}
    {T : Fin m → Route L} {nums : Fin m → QPBXTC.NumD L}
    (h : oriented o (Either fun x y => A x y ∧ ∀ i, Reading (nums i) (T i) x y) u v) :
    (∃ b, oriented b A u v) ∧ ∀ i, ∃ p ∈ nums i, ∃ s : Bool,
      let y := p.2 (if s then u else v)
      T i y y := by
  have hh : (A u v ∧ ∀ i, Reading (nums i) (T i) u v) ∨
      (A v u ∧ ∀ i, Reading (nums i) (T i) v u) := by
    cases o
    · exact h
    · exact Or.symm h
  rcases hh with ⟨ha,ht⟩ | ⟨ha,ht⟩
  · refine ⟨⟨false,ha⟩, ?_⟩
    intro i
    obtain ⟨p,hp,hh⟩ := ht i
    exact ⟨p,hp,hh.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)⟩
  · refine ⟨⟨true,ha⟩, ?_⟩
    intro i
    obtain ⟨p,hp,hh⟩ := ht i
    exact ⟨p,hp,hh.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)⟩

/-- The same guide works at all occurrences in the labelled expression. -/
theorem compile_path : ∀ (a : QPBXTC.CLEx L) (o : Bool) (u v : Config L),
    oriented o (Path a) u v → ∀ (J : Finset ℤ) (s : Bool),
      ∃ g : QPBXEncF.Gd, g.side [] = s ∧ Program a o J g u v
  | .opq _, o, u, v, h, _, s =>
    ⟨join false s (changeSet u v) ∅ (fun _ => default), rfl, h, rfl⟩
  | .un k S z z' a, o, u, v, h, J, s => by
    rw [Path] at h
    obtain ⟨x,y,b,I,O,hu,ha⟩ := unary J h
    obtain ⟨g,_,hg⟩ := compile_path a b x y (unSlot ha) ∅ false
    exact ⟨join b s I O (fun _ => g), rfl, x, y, hu, ha, hg⟩
  | .word _ S₀ z₀ z₀' a m S z z' as, o, u, v, h, J, s => by
    rw [Path, orient_fold, List.map_ofFn] at h
    let A := oriented o (Slot S₀ z₀ z₀' (Path a))
    let T (i : Fin m) := oriented o (Slot (S i) (z i) (z' i) (Path (as i)))
    obtain ⟨sd,c,d,hh⟩ := word_schedule A T h
    have ha : A (c 0) (d 0) := hh.step 0 (mem_univ _)
    have ht (i : Fin m) : T i (c i.succ) (d i.succ) := hh.step i.succ (mem_univ _)
    obtain ⟨g,hg,ha'⟩ := compile_path a o _ _ (unSlot ha) ∅ (sd 0)
    choose f hf hf' using fun i : Fin m =>
      compile_path (as i) o _ _ (unSlot (ht i)) ∅ (sd (i.val+1))
    refine ⟨join false s J ∅ (kids sd g f), rfl, rfl, c,d,?_,ha',?_⟩
    · change History _ univ u v (fun i => (kids sd g f i).side []) c d
      rw [sides_of_kids sd hg hf]
      exact hh
    · intro i
      change Program _ _ _ (kids sd g f (i.val+1)) _ _
      rw [kid]
      exact hf' i
  | .shell _ _ _ S₀ z₀ z₀' a m nums S z z' as, o, u, v, h, J, s => by
    rw [Path] at h
    let T (i : Fin m) := Slot (S i) (z i) (z' i) (Path (as i))
    obtain ⟨⟨b,hb⟩, hk⟩ := choose_shell (nums := nums) (T := T) h
    choose p hp side hs using hk
    obtain ⟨g,_,hg⟩ := compile_path a b _ _ (unSlot hb) ∅ false
    let x (i : Fin m) := if side i then u else v
    let y (i : Fin m) := (p i).2 (x i)
    choose f hf hf' using fun i : Fin m =>
      compile_path (as i) false (y i) (y i) (hs i).2.2 (changeSet (x i) (y i)) (side i)
    let base := join b false ∅ ∅ (fun _ => g)
    let gs := kids (fun _ => false) base f
    refine ⟨join false s J ∅ gs, rfl, rfl, hb, hg, ?_⟩
    intro i
    refine ⟨p i, hp i, ?_⟩
    change (let z := if (gs (i.val+1)).side [] then u else v
            let w := (p i).2 z
            T i w w ∧ Program (as i) false (changeSet z w) (gs (i.val+1)) w w)
    unfold gs
    rw [kid, hf]
    exact ⟨hs i, hf' i⟩

end QAEncoder.Thread
