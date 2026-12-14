import imbrie.QREBRotC
import imbrie.QPT2CatCode
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXEncFInjDec
import imbrie.QPCodexShellAddress
import imbrie.QREBRot

/-! # QREBRotCEx · W1-M: exchange of writers on the encoder with a reach parameter

Copy of `QREBRot` §5-§6 for `flPC pw rf`. The rotation functional `QREBRot.rotR` is unchanged: it does not
read the running label (`rotR_indep`), so it sums over the factors of a word in any order
(`rotR_word_perm`); this is the only place the spine order enters. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel QPT2Cat QPBXT
open QPBXEncF hiding bitsF
open QPBXEncFInj QPCodex.ShellAddress

namespace QREBRotC
open QREBRot

variable {L : ℕ}

/-! ## 1. The rotation functional does not read the label -/

theorem spineRot_sum {m : ℕ} (f : Fin m → ℤ → (ℤ → Bool) → QREBRot.Pass)
    (pf : Fin m → ℤ → (ℤ → Bool) → ℕ) (a : Fin m → ℤ)
    (hpf : ∀ k c r r', pf k c r = pf k c r') :
    ∀ (ks : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      spineRot f pf a ks p r = (ks.map fun k => pf k (a k) (fun _ => false)).sum
  | [], _, _ => by simp [spineRot]
  | k :: ks, p, r => by
      simp only [spineRot, List.map_cons, List.sum_cons]
      rw [spineRot_sum f pf a hpf ks (a k) _, hpf k (a k) r (fun _ => false)]

theorem spineRot_perm {m : ℕ} (f f' : Fin m → ℤ → (ℤ → Bool) → QREBRot.Pass)
    (pf : Fin m → ℤ → (ℤ → Bool) → ℕ) (a : Fin m → ℤ)
    (hpf : ∀ k c r r', pf k c r = pf k c r') {ks ks' : List (Fin m)} (hp : ks.Perm ks')
    (p p' : ℤ) (r r' : ℤ → Bool) : spineRot f pf a ks p r = spineRot f' pf a ks' p' r' := by
  rw [spineRot_sum f pf a hpf, spineRot_sum f' pf a hpf]
  exact (hp.map _).sum_eq

theorem rotR_indep (wt : ℤ → Finset ℤ → Finset ℤ → ℕ) (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r r' : ℤ → Bool),
      rotR wt plusAt v keep U g τ pos c r = rotR wt plusAt v keep U g τ pos c r'
  | .opq _, _, _, _, _ => by simp [rotR]
  | .un kd S z z' a, pos, c, r, r' => by
      have key := fun c' r1 r2 => rotR_indep wt plusAt v keep U g a (pos ++ [0]) c' r1 r2
      cases kd with
      | conj T => simp only [rotR]; congr 1; exact key _ _ _
      | pinch => simp only [rotR]; exact key _ _ _
      | offd => simp only [rotR]; exact key _ _ _
      | note _ => simp only [rotR]; exact key _ _ _
      | shell _ _ _ _ _ => simp only [rotR]; exact key _ _ _
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r, r' => by
      simp only [rotR]
      refine spineRot_perm _ _ _ _ (fun j c' r1 r2 => ?_) (List.Perm.refl _) c c r r'
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cases_zero]
        exact rotR_indep wt plusAt v keep U g a0 _ _ _ _
      · simp only [Fin.cases_succ]
        exact rotR_indep wt plusAt v keep U g (as i) _ _ _ _

/-- The factor weights of `rotR` at a word. -/
def pfacR (wt : ℤ → Finset ℤ → Finset ℤ → ℕ) (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) (pos : List ℕ) (S0 : Finset (Fin L))
    (z0 z0' : Config L) (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) : Fin (m + 1) → ℤ → (ℤ → Bool) → ℕ := Fin.cases
      (fun c' r' => rotR wt plusAt v keep U g a0 (pos ++ [0]) (entry (img S0) c')
        (flipSet r' (chargeOf r' (img S0)
          (if g.ori (pos ++ [0]) then tgt S0 z0' (plusAt 0) else tgt S0 z0 (plusAt 0)))))
      (fun k c' r' =>
        let r1 := flipSet r' (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k)))
        rotR wt plusAt v keep U g (as k) (pos ++ [k.val + 1]) (entry (img (S k)) c')
          (flipSet r1 (chargeOf r1 (img (S k))
            (if g.ori (pos ++ [k.val + 1]) then tgt (S k) (z' k) (plusAt 0)
              else tgt (S k) (z k) (plusAt 0)))))

theorem pfacR_indep (wt : ℤ → Finset ℤ → Finset ℤ → ℕ) (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) (pos : List ℕ) (S0 : Finset (Fin L))
    (z0 z0' : Config L) (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) : ∀ k c r r', pfacR wt plusAt v keep U g pos S0 z0 z0' a0 S z z' as k c r =
      pfacR wt plusAt v keep U g pos S0 z0 z0' a0 S z z' as k c r' := by
  intro j c' r1 r2
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [pfacR, Fin.cases_zero]
    exact rotR_indep wt plusAt v keep U g a0 _ _ _ _
  · simp only [pfacR, Fin.cases_succ]
    exact rotR_indep wt plusAt v keep U g (as i) _ _ _ _

theorem rotR_word_eq (wt : ℤ → Finset ℤ → Finset ℤ → ℕ) (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) (c0 : ℝ) (S0 : Finset (Fin L))
    (z0 z0' : Config L) (a0 : LEx L) (m : ℕ) (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool)
    (f : Fin (m + 1) → ℤ → (ℤ → Bool) → QREBRot.Pass) (ks : List (Fin (m + 1)))
    (hp : ks.Perm (List.finRange (m + 1))) :
    rotR wt plusAt v keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r =
      spineRot f (pfacR wt plusAt v keep U g pos S0 z0 z0' a0 S z z' as) (ancW c S0 a0 S as) ks c r := by
  have e : rotR wt plusAt v keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r =
      spineRot (Fin.cases
      (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0)
        (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c'' r'' => residualPass plusAt v keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
      (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
        (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
        (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => residualPass plusAt v keep U g (as k) (pos ++ [k.val + 1]) c'' r'')))
      (pfacR wt plusAt v keep U g pos S0 z0 z0' a0 S z z' as) (ancW c S0 a0 S as)
      (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchW U S0 a0 S as)) (ancW c S0 a0 S as)) c r := by
    rw [rotR]; rfl
  rw [e]
  exact spineRot_perm _ _ _ _ (pfacR_indep wt plusAt v keep U g pos S0 z0 z0' a0 S z z' as)
    ((QPBXEncFBits.topoF_perm _ _).trans hp.symm) c c r r

/-! ## 2. Running labels do not depend on the writer -/

section Lab
open QPCodex.ShellAddress

theorem flPC_lab (pw pw' : Wr) (rf : List ℕ → LEx L → Finset ℤ) (plusAt : ℕ → Config L)
    (v v' : KRow → ℝ) (k k' : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      (flPC pw rf plusAt v k U g τ pos c r).2.2 = (flPC pw' rf plusAt v' k' U g τ pos c r).2.2
  | .opq e, pos, c, r => by rw [flPC, flPC]
  | .un kd S z z' a, pos, c, r => by
      have ih := fun c' r' => flPC_lab pw pw' rf plusAt v v' k k' U g a (pos ++ [0]) c' r'
      rw [flPC, flPC]
      cases kd with
      | conj T =>
          simp only [unP, conjP]
          rw [slot_lab _ c _ _ _ _ _ _ _ _ ih]
      | pinch => exact slot_lab _ c _ _ _ _ _ _ _ _ ih
      | offd => exact slot_lab _ c _ _ _ _ _ _ _ _ ih
      | note _ => exact slot_lab _ c _ _ _ _ _ _ _ _ ih
      | shell _ _ _ _ _ => exact slot_lab _ c _ _ _ _ _ _ _ _ ih
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flPC_word, flPC_word]
      show (QPBXLab.spineO _ _ _ c r).2.2 = (QPBXLab.spineO _ _ _ c r).2.2
      apply spine_lab
      intro j c' r'
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [facPC, Fin.cases_zero]
        exact slot_lab _ _ _ _ _ _ _ _ _ _ fun c'' r'' =>
          flPC_lab pw pw' rf plusAt v v' k k' U g a0 _ c'' r''
      · simp only [facPC, Fin.cases_succ]
        exact coll_lab _ _ _ _ _ _ _ _ _ fun c'' r'' =>
          flPC_lab pw pw' rf plusAt v v' k k' U g (as i) _ c'' r''

end Lab

/-! ## 3. The exchange -/

section Rot
open QPCodex.ShellAddress

/-- **EXCHANGE**: two writers (same contact order) differ, in any per-operation statistic and in each pass,
exactly by their rotation functionals. -/
theorem flPC_st (h : QPT2Cat.Op → ℕ) (pw pw' : Wr) (rf : List ℕ → LEx L → Finset ℤ) (plusAt : ℕ → Config L) (val v : KRow → ℝ)
    (keep k : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      st h (flPC pw rf plusAt val keep U g τ pos c r).1 +
          rotR (fun c A a => st h (pw' c A a)) plusAt v k U g τ pos c r =
        st h (flPC pw' rf plusAt val keep U g τ pos c r).1 +
          rotR (fun c A a => st h (pw c A a)) plusAt v k U g τ pos c r ∧
      st h (flPC pw rf plusAt val keep U g τ pos c r).2.1 +
          rotR (fun c A a => st h (pw' c A a)) plusAt v k U g τ pos c r =
        st h (flPC pw' rf plusAt val keep U g τ pos c r).2.1 +
          rotR (fun c A a => st h (pw c A a)) plusAt v k U g τ pos c r
  | .opq e, pos, c, r => by simp [flPC, rotR]
  | .un kd S z z' a, pos, c, r => by
      have ih := fun c' r' => flPC_st h pw pw' rf plusAt val v keep k U g a (pos ++ [0]) c' r'
      have hs := fun r0 => slot_st h (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt kd))
        (tgt S z' (slotPlus plusAt kd)) (fun c' r' => flPC pw rf plusAt val keep U g a (pos ++ [0]) c' r')
        (fun c' r' => flPC pw' rf plusAt val keep U g a (pos ++ [0]) c' r') (nodeRows plusAt val keep kd z z')
        (flPC_lab pw pw' rf plusAt val val keep keep U g a _ _ _)
      have hgen : ∀ r0 : ℤ → Bool,
          st h (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt kd)) (tgt S z' (slotPlus plusAt kd))
            (fun c' r' => flPC pw rf plusAt val keep U g a (pos ++ [0]) c' r') (nodeRows plusAt val keep kd z z')).1 +
            rotR (fun c A a => st h (pw' c A a)) plusAt v k U g a (pos ++ [0]) (entry (img S) c)
              (flipSet r0 (chargeOf r0 (img S) (if g.ori pos then tgt S z' (slotPlus plusAt kd)
                else tgt S z (slotPlus plusAt kd)))) =
          st h (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt kd)) (tgt S z' (slotPlus plusAt kd))
            (fun c' r' => flPC pw' rf plusAt val keep U g a (pos ++ [0]) c' r') (nodeRows plusAt val keep kd z z')).1 +
            rotR (fun c A a => st h (pw c A a)) plusAt v k U g a (pos ++ [0]) (entry (img S) c)
              (flipSet r0 (chargeOf r0 (img S) (if g.ori pos then tgt S z' (slotPlus plusAt kd)
                else tgt S z (slotPlus plusAt kd)))) ∧
          st h (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt kd)) (tgt S z' (slotPlus plusAt kd))
            (fun c' r' => flPC pw rf plusAt val keep U g a (pos ++ [0]) c' r') (nodeRows plusAt val keep kd z z')).2.1 +
            rotR (fun c A a => st h (pw' c A a)) plusAt v k U g a (pos ++ [0]) (entry (img S) c)
              (flipSet r0 (chargeOf r0 (img S) (if g.ori pos then tgt S z' (slotPlus plusAt kd)
                else tgt S z (slotPlus plusAt kd)))) =
          st h (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt kd)) (tgt S z' (slotPlus plusAt kd))
            (fun c' r' => flPC pw' rf plusAt val keep U g a (pos ++ [0]) c' r') (nodeRows plusAt val keep kd z z')).2.1 +
            rotR (fun c A a => st h (pw c A a)) plusAt v k U g a (pos ++ [0]) (entry (img S) c)
              (flipSet r0 (chargeOf r0 (img S) (if g.ori pos then tgt S z' (slotPlus plusAt kd)
                else tgt S z (slotPlus plusAt kd)))) := by
        intro r0
        obtain ⟨s1, s2⟩ := hs r0
        obtain ⟨i1, i2⟩ := ih (entry (img S) c) (flipSet r0 (chargeOf r0 (img S)
          (if g.ori pos then tgt S z' (slotPlus plusAt kd) else tgt S z (slotPlus plusAt kd))))
        exact ⟨by omega, by omega⟩
      cases kd with
      | conj T =>
          rw [flPC, flPC]
          simp only [rotR, unP, conjP]
          obtain ⟨s1, s2⟩ := hgen (flipSet r (g.chI pos ∩ (U ∩ ndS T)))
          constructor
          · rw [st_append, st_append, st_append, st_append]; omega
          · rw [st_append, st_append, st_append, st_append]; omega
      | pinch => rw [flPC, flPC]; simp only [rotR, unP]; exact hgen r
      | offd => rw [flPC, flPC]; simp only [rotR, unP]; exact hgen r
      | note _ => rw [flPC, flPC]; simp only [rotR, unP]; exact hgen r
      | shell _ _ _ _ _ => rw [flPC, flPC]; simp only [rotR, unP]; exact hgen r
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flPC_word, flPC_word]
      rw [rotR_word_eq (fun c A a => st h (pw' c A a)) plusAt v k U g c0 S0 z0 z0' a0 m S z z' as pos c r
        (facPC pw' rf plusAt val keep U g pos S0 z0 z0' a0 S z z' as) _ (QPBXEncFBits.topoF_perm _ _),
        rotR_word_eq (fun c A a => st h (pw c A a)) plusAt v k U g c0 S0 z0 z0' a0 m S z z' as pos c r
        (facPC pw' rf plusAt val keep U g pos S0 z0 z0' a0 S z z' as) _ (QPBXEncFBits.topoF_perm _ _)]
      refine hdr_st h _ _ _ _ _ (spine_st h _ _ _ _ _ _ ?hl ?hl' ?hI _ c r)
      case hl =>
        intro j c' r'
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [facPC, Fin.cases_zero]
          exact slot_lab _ _ _ _ _ _ _ _ _ _ fun c'' r'' =>
            flPC_lab pw pw' rf plusAt val val keep keep U g a0 _ c'' r''
        · simp only [facPC, Fin.cases_succ]
          exact coll_lab _ _ _ _ _ _ _ _ _ fun c'' r'' =>
            flPC_lab pw pw' rf plusAt val val keep keep U g (as i) _ c'' r''
      case hl' => intro j c' r'; rfl
      case hI =>
        intro j c' r'
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [facPC, pfacR, Fin.cases_zero]
          have := slot_st h (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flPC pw rf plusAt val keep U g a0 (pos ++ [0]) c'' r'')
            (fun c'' r'' => flPC pw' rf plusAt val keep U g a0 (pos ++ [0]) c'' r'') (fun _ => [])
            (flPC_lab pw pw' rf plusAt val val keep keep U g a0 (pos ++ [0]) _ _)
          have ih := flPC_st h pw pw' rf plusAt val v keep k U g a0 (pos ++ [0]) (entry (img S0) c')
            (flipSet r' (chargeOf r' (img S0)
              (if g.ori (pos ++ [0]) then tgt S0 z0' (plusAt 0) else tgt S0 z0 (plusAt 0))))
          omega
        · simp only [facPC, pfacR, Fin.cases_succ]
          have := coll_st h (g.ori (pos ++ [i.val + 1]))
            (g.chI (pos ++ [i.val + 1]) ∩ (img (S i) ∪ usubF (as i))) c' r' (img (S i))
            (tgt (S i) (z i) (plusAt 0)) (tgt (S i) (z' i) (plusAt 0))
            (fun c'' r'' => flPC pw rf plusAt val keep U g (as i) (pos ++ [i.val + 1]) c'' r'')
            (fun c'' r'' => flPC pw' rf plusAt val keep U g (as i) (pos ++ [i.val + 1]) c'' r'')
            (flPC_lab pw pw' rf plusAt val val keep keep U g (as i) (pos ++ [i.val + 1]) _ _)
          have ih := flPC_st h pw pw' rf plusAt val v keep k U g (as i) (pos ++ [i.val + 1])
            (entry (img (S i)) c')
            (flipSet (flipSet r' (g.chI (pos ++ [i.val + 1]) ∩ (img (S i) ∪ usubF (as i))))
              (chargeOf (flipSet r' (g.chI (pos ++ [i.val + 1]) ∩ (img (S i) ∪ usubF (as i))))
                (img (S i)) (if g.ori (pos ++ [i.val + 1]) then tgt (S i) (z' i) (plusAt 0)
                  else tgt (S i) (z i) (plusAt 0))))
          omega

end Rot

end QREBRotC
