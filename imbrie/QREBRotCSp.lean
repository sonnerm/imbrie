import imbrie.QREBRotCW
import imbrie.QPT2CatCode
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPBXLabRec
import imbrie.QPBXR1
import imbrie.QPBXM3W
import imbrie.QREBRot
import imbrie.QPBXEncFRec
import imbrie.QPBXLabEnc
import imbrie.QPBXM2R

/-! # QREBRotCSp · W1-M: closure, traces and word-only flows of the encoder with a reach parameter

Copy of `QREBRotInj` §5 for `flPC pw rf`, any writer `pw` with `WrOK pw`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel QPT2Cat QPBXT
open QPBXEncF QPBXLabRec QPBXR1 QPBXM3W

namespace QREBRotC
open QREBRot

variable {L : ℕ}

section Fl
variable (pw : Wr) (rf : List ℕ → LEx L → Finset ℤ) (hW : WrOK pw) (plusAt : ℕ → Config L)
  (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
open QPBXEncFRec QPBXLab QPBXM2R QPBXM3W
theorem unPC_cl (k : UKind L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → QREBRot.Pass) (hCl : Cl L r)
    (hs : ∀ r0, Cl L r0 → Cl L (slot r0).2.2) : Cl L (unP pw k U chI chO c r slot).2.2 := by
  cases k with
  | conj T =>
      unfold unP conjP
      simp only
      have hA : chI ∩ (U ∩ ndS T) ⊆ QPBXT.img (Finset.univ : Finset (Fin L)) := fun x hx =>
        ndS_sub T (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
      have hB : chO ∩ (U ∩ ndS T) ⊆ QPBXT.img (Finset.univ : Finset (Fin L)) := fun x hx =>
        ndS_sub T (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
      exact cl_flip (hs _ (cl_flip hCl hA)) hB
  | _ => exact hs r hCl

theorem PS_unPC (hW : WrOK pw) (k : UKind L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → QREBRot.Pass) (X : List KRow) (hCl : Cl L r)
    (hs : ∀ r0, Cl L r0 → PS (slot r0).1 (slot r0).2.1 c r0 (slot r0).2.2 X) :
    PS (unP pw k U chI chO c r slot).1 (unP pw k U chI chO c r slot).2.1 c r
      (unP pw k U chI chO c r slot).2.2 X := by
  cases k with
  | conj T =>
      unfold unP conjP
      simp only
      have hA : chI ∩ (U ∩ ndS T) ⊆ ndS T := fun x hx =>
        (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
      have hB : chO ∩ (U ∩ ndS T) ⊆ ndS T := fun x hx =>
        (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
      have h1 := hs _ (cl_flip hCl (hA.trans (ndS_sub T)))
      have h2 := PS_append (PS_append (hW.ps c _ _ hA r) h1) (hW.ps c _ _ hB _)
      simpa using h2
  | _ => exact hs r hCl

theorem flPC_cl (U : Finset ℤ) (g : Gd) : ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
    Cl L r → Cl L (flPC pw rf plusAt val keep U g τ pos c r).2.2
  | .opq e, pos, _, _, h => by
      rw [flPC]
      exact cl_flip h fun x hx => ndS_sub _ (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
  | .un k S z z' a, pos, c, r, h => by
      rw [flPC]
      exact unPC_cl pw k U _ _ c r _ h fun r0 h0 =>
        slotF_cl _ c r0 (img S) _ _ _ _ (img_sub_univ S) h0
          (fun c' r1 h1 => flPC_cl U g a _ c' r1 h1)
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r, h => by
      rw [flPC]
      simp only
      refine spineO_cl _ _ ?_ _ _ _ h
      intro j c' r' h'
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.cases_zero]
        exact slotF_cl _ c' r' (img S0) _ _ _ _ (img_sub_univ S0) h'
          (fun c'' r1 h1 => flPC_cl U g a0 _ c'' r1 h1)
      · simp only [Fin.cases_succ]
        exact collF_cl _ _ c' r' (img (S k)) _ _ _ (img_sub_univ _) (jump_sub g _ (S k) (as k)) h'
          (fun c'' r1 h1 => flPC_cl U g (as k) _ c'' r1 h1)

include hW in
/-- **The two-pass trace of the gap-chained code along ANY guide**: the rows of the two passes are a
permutation of `keptRowsOf`, and pass 2 reversed restores the label. -/
theorem flPC_spec (U : Finset ℤ) (g : Gd) : ∀ (τ : LEx L), LOK τ →
    ∀ (pos : List ℕ) (c : ℤ) (r : ℤ → Bool), Cl L r →
      PS (flPC pw rf plusAt val keep U g τ pos c r).1 (flPC pw rf plusAt val keep U g τ pos c r).2.1 c r
        (flPC pw rf plusAt val keep U g τ pos c r).2.2 (keptRowsOf plusAt val keep τ)
  | .opq e, _, pos, c, r, _ => by
      have h : keptRowsOf plusAt val keep (.opq e) = [] := by simp [keptRowsOf, shellRows]
      rw [h, flPC]
      exact PS_portOf c _ r
  | .un k S z z' a, hl, pos, c, r, hr => by
      rw [keptRowsOf_un, flPC]
      refine PS_unPC pw hW k U _ _ c r _ _ hr fun r0 h0 => ?_
      refine PS_slotF (g.ori pos) c r0 (img S) _ _ _ _ _ _ (img_sub_univ S) h0
        (fun c' r1 h1 => flPC_spec U g a hl.2 _ c' r1 h1) ?_ ?_
      · intro c' s hs1 hs2 hs3
        cases k with
        | shell σ c0 κ n cs =>
            obtain ⟨hS, hσ⟩ := hl.1
            subst hS
            exact shell_rows plusAt val keep σ hσ z z' r0 _ h0
              (flPC_cl pw rf plusAt val keep U g a _ c' _
                (cl_flip h0 ((chargeOf_sub _ _ _).trans (img_sub_univ σ.S))))
              s c' hs1 hs2 hs3
        | _ => rfl
      · intro c' s hs1 hs2 hs3
        cases k with
        | shell σ c0 κ n cs =>
            obtain ⟨hS, hσ⟩ := hl.1
            subst hS
            exact shell_rows plusAt val keep σ hσ z z' _ r0
              (flPC_cl pw rf plusAt val keep U g a _ c' _
                (cl_flip h0 ((chargeOf_sub _ _ _).trans (img_sub_univ σ.S)))) h0
              s c' hs1 hs2 hs3
        | _ => rfl
  | .word c0 S0 z0 z0' a0 m S z z' as, hl, pos, c, r, hr => by
      rw [keptRowsOf_word, ← facRows_flatten, flPC]
      simp only
      refine PS_perm (PS_append (PS_empties _ (hdrF_empties g pos m) c r)
        (PS_perm (spineO_ps _ _ (facRows plusAt val keep a0 as) ?_ ?_ _ c r hr)
          (mem_perm_flatten _ (topoF_perm _ _)))) (by simp)
      · intro j c' r' h'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cases_zero, facRows]
          have := PS_slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flPC pw rf plusAt val keep U g a0 (pos ++ [0]) c'' r'')
            (fun _ => []) (keptRowsOf plusAt val keep a0) [] (img_sub_univ _) h'
            (fun c'' r1 h1 => flPC_spec U g a0 hl.1 _ c'' r1 h1)
            (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
          rwa [List.append_nil] at this
        · simp only [Fin.cases_succ, facRows]
          exact PS_collF _ _ c' r' (img (S k)) _ _ _ _ (img_sub_univ _)
            (jump_sub g _ (S k) (as k)) h'
            (fun c'' r1 h1 => flPC_spec U g (as k) (hl.2 k) _ c'' r1 h1)
      · intro j c' r' h'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cases_zero]
          exact slotF_cl _ c' r' (img S0) _ _ _ _ (img_sub_univ S0) h'
            (fun c'' r1 h1 => flPC_cl pw rf plusAt val keep U g a0 _ c'' r1 h1)
        · simp only [Fin.cases_succ]
          exact collF_cl _ _ c' r' (img (S k)) _ _ _ (img_sub_univ _) (jump_sub g _ (S k) (as k)) h'
            (fun c'' r1 h1 => flPC_cl pw rf plusAt val keep U g (as k) _ c'' r1 h1)

include hW in
/-- **WORD-Q**: the gap-chained flows are word-only. -/
theorem flPC_w (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      AllW (flPC pw rf plusAt val keep U g τ pos c r).1 ∧ AllW (flPC pw rf plusAt val keep U g τ pos c r).2.1
  | .opq _, _, _, _ => by
      rw [flPC]
      exact ⟨allW_cons (portOf_w _ _) allW_nil, allW_cons (portOf_w _ _) allW_nil⟩
  | .un k S z z' a, pos, c, r => by
      rw [flPC]
      have hs := fun r0 => slotF_w (g.ori pos) c r0 (img S)
        (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
        (fun c' r' => flPC pw rf plusAt val keep U g a (pos ++ [0]) c' r')
        (nodeRows plusAt val keep k z z')
        (fun c' r' => flPC_w U g a _ c' r')
      cases k with
      | conj T =>
          unfold unP conjP
          simp only
          exact ⟨allW_append (allW_append (hW.allW _ _ _) (hs _).1) (hW.allW _ _ _),
            allW_append (allW_append (hW.allW _ _ _) (hs _).2) (hW.allW _ _ _)⟩
      | _ => exact hs r
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flPC]
      simp only
      refine ⟨allW_append (allW_hdrF _ _ _) (QPBXLab.spineO_w _ _ ?_ _ c r).1,
        allW_append (allW_hdrF _ _ _) (QPBXLab.spineO_w _ _ ?_ _ c r).2⟩
      all_goals
        intro j c' r'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cases_zero]
          exact slotF_w _ _ _ _ _ _ _ _ fun c'' r'' => flPC_w U g a0 _ c'' r''
        · simp only [Fin.cases_succ]
          unfold collF
          simp only
          have hs := slotF_w (g.ori (pos ++ [k.val + 1])) c'
            (flipSet r' (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k)))) (img (S k))
            (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flPC pw rf plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'')
            (fun _ => []) (fun c'' r'' => flPC_w U g (as k) _ c'' r'')
          exact ⟨allW_append (allW_append (allW_cons (portOf_w _ _) allW_nil) hs.1)
              (allW_cons (portOf_w _ _) allW_nil),
            allW_append (allW_append (allW_cons (portOf_w _ _) allW_nil) hs.2)
              (allW_cons (portOf_w _ _) allW_nil)⟩
end Fl

end QREBRotC
