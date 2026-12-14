import imbrie.QPBXWO3
import imbrie.QPBXR1
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTerms

/-! # QPBXM2R · REC-C (package M2)

Slot and canonical flow trace (`flC_spec`) for REC-C: the kept rows of the canonical encoder
flow `flC` are a permutation of `keptRowsOf`.  Mirror of `QPBXR1.hRecRows`; the slot trace is
made up to permutation (`FP`), and the spine of the sorted colleagues is traced by induction on
the list.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPT2Cat QPT2Code QPBXT QPBXW3

namespace QPBXM2R

open QPBXR1

section Trace
variable {L : ℕ}

/-- `FSpec` up to a permutation of the rows. -/
def FP (fs : List Flow) (c : ℤ) (r r' : ℤ → Bool) (X : List KRow) : Prop :=
  ∃ X', X'.Perm X ∧ FSpec fs c r r' X'

theorem FP_perm {fs : List Flow} {c : ℤ} {r r' : ℤ → Bool} {X Y : List KRow}
    (h : FP fs c r r' X) (hp : X.Perm Y) : FP fs c r r' Y := by
  obtain ⟨X', h1, h2⟩ := h
  exact ⟨X', h1.trans hp, h2⟩

theorem FP_append {fs fs' : List Flow} {c : ℤ} {r r' r'' : ℤ → Bool} {X X' : List KRow}
    (h : FP fs c r r' X) (h' : FP fs' c r' r'' X') : FP (fs ++ fs') c r r'' (X ++ X') := by
  obtain ⟨A, hA, hA'⟩ := h
  obtain ⟨B, hB, hB'⟩ := h'
  exact ⟨A ++ B, hA.append hB, FSpec_append hA' hB'⟩

theorem FP_node (d : ℤ) (kids : List Flow) (c : ℤ) (r r2 : ℤ → Bool) (Xk : List KRow)
    (hk : FP kids (c + d) r r2 Xk) :
    FP [Flow.node d Kind.word kids []] c r r2 Xk := by
  obtain ⟨A, hA, hA'⟩ := hk
  refine ⟨A, hA, ?_⟩
  have := FSpec_node d kids [] c r r2 A [] hA' (fun s _ _ _ => rfl)
  simpa using this

/-- **One slot with rows of the inner trace depending on the entry state.** -/
theorem FSpec_slotG (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (Xin : ℤ → (ℤ → Bool) → List KRow) (Xown : List KRow)
    (hW : W ⊆ QPBXT.img (Finset.univ : Finset (Fin L))) (hCl : Cl L r)
    (hin : ∀ c' r1, Cl L r1 → FSpec (inner c' r1).1 c' r1 (inner c' r1).2 (Xin c' r1))
    (hown : ∀ (c' : ℤ) (s : MSt), s.cur = c' → s.zl = flipSet r (chargeOf r W T) →
      s.zr = flipSet (inner c' (flipSet r (chargeOf r W T))).2
        (chargeOf (inner c' (flipSet r (chargeOf r W T))).2 W T') →
      (rows c').map (mkRow s) = Xown) :
    FSpec (slotFlow c r W T T' inner rows).1 c r (slotFlow c r W T T' inner rows).2
      (Xin (if h : W.Nonempty then W.min' h else c) (flipSet r (chargeOf r W T)) ++ Xown) := by
  unfold slotFlow
  simp only []
  set c' : ℤ := if h : W.Nonempty then W.min' h else c with hc'
  set r1 := flipSet r (chargeOf r W T) with hr1
  set kr := inner c' r1 with hkr
  have hp := FSpec_portOf c (chargeOf r W T) r
  have hcc : c + (c' - c) = c' := by omega
  have hk : FSpec (kr.1 ++ [portOf c' (chargeOf kr.2 W T')]) (c + (c' - c)) r1
      (flipSet kr.2 (chargeOf kr.2 W T')) (Xin c' r1 ++ []) := by
    rw [hcc]
    exact FSpec_append (hin c' r1 (cl_flip hCl ((chargeOf_sub r W T).trans hW)))
      (FSpec_portOf c' _ _)
  have hn := FSpec_node (c' - c) _ (rows c') c r1 (flipSet kr.2 (chargeOf kr.2 W T')) (Xin c' r1 ++ [])
    Xown hk (fun s hs1 hs2 hs3 => hown c' s (by rw [hs1, hcc]) hs2 hs3)
  have ha := FSpec_append hp hn
  have eX : ([] ++ (Xin c' r1 ++ [] ++ Xown) : List KRow) = Xin c' r1 ++ Xown := by simp
  rw [eX] at ha
  exact ha

/-- **One slot, rows up to permutation.** -/
theorem FP_slot (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (Xin Xown : List KRow)
    (hW : W ⊆ QPBXT.img (Finset.univ : Finset (Fin L))) (hCl : Cl L r)
    (hin : ∀ c' r1, Cl L r1 → FP (inner c' r1).1 c' r1 (inner c' r1).2 Xin)
    (hown : ∀ (c' : ℤ) (s : MSt), s.cur = c' → s.zl = flipSet r (chargeOf r W T) →
      s.zr = flipSet (inner c' (flipSet r (chargeOf r W T))).2
        (chargeOf (inner c' (flipSet r (chargeOf r W T))).2 W T') →
      (rows c').map (mkRow s) = Xown) :
    FP (slotFlow c r W T T' inner rows).1 c r (slotFlow c r W T T' inner rows).2
      (Xin ++ Xown) := by
  have hin' : ∀ c' r1, ∃ X, Cl L r1 → X.Perm Xin ∧
      FSpec (inner c' r1).1 c' r1 (inner c' r1).2 X := by
    intro c' r1
    by_cases h : Cl L r1
    · obtain ⟨X, h1, h2⟩ := hin c' r1 h
      exact ⟨X, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose X hX using hin'
  have hs := FSpec_slotG c r W T T' inner rows X Xown hW hCl (fun c' r1 h => (hX c' r1 h).2) hown
  have hcl1 : Cl L (flipSet r (chargeOf r W T)) := cl_flip hCl ((chargeOf_sub r W T).trans hW)
  exact ⟨_, ((hX _ _ hcl1).1).append (List.Perm.refl _), hs⟩

/-- The spine traces the rows of its slots in list order, if every slot does. -/
theorem spine_fp {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (a : Fin m → ℤ)
    (X : Fin m → List KRow)
    (hg : ∀ k c' r', Cl L r' → FP (g k c' r').1 c' r' (g k c' r').2 (X k))
    (hcl : ∀ k c' r', Cl L r' → Cl L (g k c' r').2) :
    ∀ (l : List (Fin m)) (p : ℤ) (r : ℤ → Bool), Cl L r →
      FP (spine g a l p r).1 p r (spine g a l p r).2 (l.map X).flatten ∧
        Cl L (spine g a l p r).2
  | [], p, r, hr => by
      refine ⟨⟨[], List.Perm.refl _, ?_⟩, hr⟩
      simpa [spine] using FSpec_nil p r
  | k :: ks, p, r, hr => by
      have h1 := hg k (a k) r hr
      have c1 := hcl k (a k) r hr
      obtain ⟨h2, c2⟩ := spine_fp g a X hg hcl ks (a k) (g k (a k) r).2 c1
      have h3 := FP_append h1 h2
      have h4 := FP_node (a k - p) ((g k (a k) r).1 ++ (spine g a ks (a k) (g k (a k) r).2).1) p r
        (spine g a ks (a k) (g k (a k) r).2).2 _ (by rw [add_sub_cancel]; exact h3)
      refine ⟨?_, c2⟩
      simpa [spine] using h4

theorem mem_perm_flatten {m : ℕ} (X : Fin m → List KRow) {l l' : List (Fin m)}
    (h : l.Perm l') : (l.map X).flatten.Perm (l'.map X).flatten := by
  have := h.flatMap_right X
  simpa [List.flatMap_def] using this

theorem spine_cl {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (a : Fin m → ℤ)
    (hcl : ∀ k c' r', Cl L r' → Cl L (g k c' r').2) :
    ∀ (l : List (Fin m)) (p : ℤ) (r : ℤ → Bool), Cl L r → Cl L (spine g a l p r).2
  | [], _, _, hr => hr
  | k :: ks, _, r, hr => spine_cl g a hcl ks (a k) _ (hcl k (a k) r hr)

theorem word_step {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (a : Fin m → ℤ)
    (X : Fin m → List KRow) (x0 : List Flow × (ℤ → Bool)) (X0 : List KRow) (c : ℤ) (r : ℤ → Bool)
    (hx0 : FP x0.1 c r x0.2 X0) (hc0 : Cl L x0.2)
    (hg : ∀ k c' r', Cl L r' → FP (g k c' r').1 c' r' (g k c' r').2 (X k))
    (hcl : ∀ k c' r', Cl L r' → Cl L (g k c' r').2) (ord : List (Fin m))
    (hord : ord.Perm (List.finRange m)) :
    FP (x0.1 ++ (spine g a ord c x0.2).1) c r (spine g a ord c x0.2).2
      (X0 ++ ((List.finRange m).map X).flatten) := by
  obtain ⟨h, -⟩ := spine_fp g a X hg hcl ord c x0.2 hc0
  exact FP_append hx0 (FP_perm h (mem_perm_flatten X hord))

section Fl
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

theorem flC_cl : ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool), Cl L r →
    Cl L (flC plusAt val keep τ c r).2
  | .opq _, _, _, h => h
  | .un k S z z' a, c, r, h => by
      exact slot_cl c r _ _ _ _ _ (img_sub_univ S) h (fun c' r1 h1 => flC_cl a c' r1 h1)
  | .word c0 S0 z0 z0' a0 m S z z' as, c, r, h => by
      dsimp only [flC]
      refine spine_cl _ _ ?_ _ _ _ ?_
      · intro k c' r' h'
        exact slot_cl c' r' (img (S k)) _ _ (fun c'' r'' => flC plusAt val keep (as k) c'' r'')
          (fun _ => []) (img_sub_univ _) h' (fun c'' r1 h1 => flC_cl (as k) c'' r1 h1)
      · exact slot_cl c r _ _ _ _ _ (img_sub_univ S0) h (fun c' r1 h1 => flC_cl a0 c' r1 h1)

theorem flC_spec : ∀ (τ : LEx L), LOK τ → ∀ (c : ℤ) (r : ℤ → Bool), Cl L r →
    FP (flC plusAt val keep τ c r).1 c r (flC plusAt val keep τ c r).2
      (keptRowsOf plusAt val keep τ)
  | .opq _, _, c, r, _ => ⟨[], List.Perm.refl _, FSpec_nil c r⟩
  | .un k S z z' a, hl, c, r, hr => by
      rw [keptRowsOf_un]
      refine FP_slot c r (img S) _ _ _ _ _ _ (img_sub_univ S) hr
        (fun c' r1 h1 => flC_spec a hl.2 c' r1 h1) ?_
      intro c' s hs1 hs2 hs3
      cases k with
      | shell σ c0 κ n cs =>
          have hl1 : S = σ.S ∧ WOK σ := hl.1
          obtain ⟨hS, hσ⟩ := hl1
          subst hS
          exact shell_rows plusAt val keep σ hσ z z' r _ hr
            (flC_cl plusAt val keep a c' _
              (cl_flip hr ((chargeOf_sub _ _ _).trans (img_sub_univ σ.S))))
            s c' hs1 hs2 hs3
      | _ => rfl
  | .word c0 S0 z0 z0' a0 m S z z' as, hl, c, r, hr => by
      rw [keptRowsOf_word]
      dsimp only [flC]
      have h0 := FP_slot c r (img S0) (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c' r' => flC plusAt val keep a0 c' r') (fun _ => []) (keptRowsOf plusAt val keep a0) []
        (img_sub_univ _) hr (fun c' r1 h1 => flC_spec a0 hl.1 c' r1 h1) (fun _ _ _ _ _ => rfl)
      have hc0 := slot_cl c r (img S0) (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c' r' => flC plusAt val keep a0 c' r') (fun _ => []) (img_sub_univ _) hr
        (fun c' r1 h1 => flC_cl plusAt val keep a0 c' r1 h1)
      have hg : ∀ (k : Fin m) (c' : ℤ) (r' : ℤ → Bool), Cl L r' →
          FP (slotFlow c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
            (tgt (S k) (z' k) (plusAt 0)) (fun c'' r'' => flC plusAt val keep (as k) c'' r'')
            (fun _ => [])).1 c' r'
            (slotFlow c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
            (tgt (S k) (z' k) (plusAt 0)) (fun c'' r'' => flC plusAt val keep (as k) c'' r'')
            (fun _ => [])).2 (keptRowsOf plusAt val keep (as k)) := by
        intro k c' r' h'
        have := FP_slot c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
          (fun c'' r'' => flC plusAt val keep (as k) c'' r'') (fun _ => [])
          (keptRowsOf plusAt val keep (as k)) [] (img_sub_univ _) h'
          (fun c'' r1 h1 => flC_spec (as k) (hl.2 k) c'' r1 h1) (fun _ _ _ _ _ => rfl)
        simpa using this
      have hcl : ∀ (k : Fin m) (c' : ℤ) (r' : ℤ → Bool), Cl L r' →
          Cl L (slotFlow c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
            (tgt (S k) (z' k) (plusAt 0)) (fun c'' r'' => flC plusAt val keep (as k) c'' r'')
            (fun _ => [])).2 := by
        intro k c' r' h'
        exact slot_cl c' r' (img (S k)) _ _ (fun c'' r'' => flC plusAt val keep (as k) c'' r'')
          (fun _ => []) (img_sub_univ _) h' (fun c'' r1 h1 => flC_cl plusAt val keep (as k) c'' r1 h1)
      rw [List.append_nil] at h0
      exact word_step _ _ _ _ _ _ _ h0 hc0 hg hcl _ (List.mergeSort_perm _ _)

end Fl

end Trace

end QPBXM2R
