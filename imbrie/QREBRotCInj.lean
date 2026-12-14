import imbrie.QREBRotCW
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTCFiber
import imbrie.QPBXEncF
import imbrie.QPBXEncFInjDec
import imbrie.QREBRot

/-! # QREBRotCInj · W1-M: markers, lengths and decoding of the encoder with a reach parameter

Copy of `QREBRotInj` §2-§3 for `flPC pw rf`, any writer `pw` with `WrOK pw`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel QPBXW QPT2Cat QPBXT
open QPBXTCFiber QPBXEncF QPBXEncFInj

namespace QREBRotC
open QREBRot

variable {L : ℕ}

section Enc
theorem conjPC_fst (pw : Wr) (T : Op L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → QREBRot.Pass) :
    (conjP pw T U chI chO c r slot).1 =
      pw c (ndS T) (chI ∩ (U ∩ ndS T)) ++ (slot (flipSet r (chI ∩ (U ∩ ndS T)))).1 ++
        pw c (ndS T) (chO ∩ (U ∩ ndS T)) := rfl
variable (pw : Wr) (rf : List ℕ → LEx L → Finset ℤ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

/-- **No orientation marker at the top level of a pass.** -/
theorem flPC_noMk (hW : WrOK pw) (U : Finset ℤ) (g : Gd) (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    QPBXLab.mkO ∉ (flPC pw rf plusAt val keep U g τ pos c r).1 := by
  cases τ with
  | opq e =>
      rw [flPC]
      simp only [List.mem_singleton]
      exact fun h => QPBXLabInj.portOf_ne_mkO _ _ h.symm
  | un k S z z' a =>
      rw [flPC]
      cases k with
      | conj T =>
          simp only [unP]
          rw [conjPC_fst]
          simp only [List.mem_append, not_or]
          exact ⟨⟨hW.noMk _ _ _, slotF_noMk _ _ _ _ _ _ _ _⟩, hW.noMk _ _ _⟩
      | _ => exact slotF_noMk _ _ _ _ _ _ _ _
  | word c0 S0 z0 z0' a0 m S z z' as =>
      rw [flPC_word]
      simp only [List.mem_append, not_or]
      exact ⟨hdrF_noMk _ _ _, QPBXLabInj.spineO_noMk _ _ _ _ _⟩

/-- **Both passes have the same top-level length.** -/
theorem flPC_len (U : Finset ℤ) (g : Gd) (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    (flPC pw rf plusAt val keep U g τ pos c r).1.length = (flPC pw rf plusAt val keep U g τ pos c r).2.1.length := by
  cases τ with
  | opq e => rw [flPC]
  | un k S z z' a =>
      rw [flPC]
      cases k with
      | conj T =>
          simp only [unP, conjP, List.length_append]
          rw [slotF_fst_length, slotF_snd_length]
      | _ => simp only [unP]; rw [slotF_fst_length, slotF_snd_length]
  | word c0 S0 z0 z0' a0 m S z z' as =>
      rw [flPC_word]
      simp only [List.length_append]
      rw [QPBXLabInj.spineO_fst_length_snd]

end Enc
section Dec
variable (pw : Wr) (rf : List ℕ → LEx L → Finset ℤ) (hW : WrOK pw) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep keep' : SInfo L → KRow → Bool)

include hW in
theorem flPC_slot_inj (U : Finset ℤ) (g g' : Gd) (pos : List ℕ) (k : UKind L) (S : Finset (Fin L))
    (z z' u u' : Config L) (a b : LEx L) (Q : Prop)
    (hz : z ∈ labs S) (hz' : z' ∈ labs S) (hu : u ∈ labs S) (hu' : u' ∈ labs S)
    (hI : ∀ c r, (flPC pw rf plusAt val keep U g a (pos ++ [0]) c r).1 =
        (flPC pw rf plusAt val keep' U g' b (pos ++ [0]) c r).1 →
      Q ∧ (flPC pw rf plusAt val keep U g a (pos ++ [0]) c r).2.2 =
        (flPC pw rf plusAt val keep' U g' b (pos ++ [0]) c r).2.2)
    (c : ℤ) (r : ℤ → Bool)
    (h : (slotF (g.ori pos) c r (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flPC pw rf plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z')).1 =
        (slotF (g'.ori pos) c r (img S) (tgt S u (slotPlus plusAt k)) (tgt S u' (slotPlus plusAt k))
          (fun c' r' => flPC pw rf plusAt val keep' U g' b (pos ++ [0]) c' r')
          (nodeRows plusAt val keep' k u u')).1) :
    (z = u ∧ z' = u' ∧ Q) ∧
      (slotF (g.ori pos) c r (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flPC pw rf plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z')).2.2 =
        (slotF (g'.ori pos) c r (img S) (tgt S u (slotPlus plusAt k)) (tgt S u' (slotPlus plusAt k))
          (fun c' r' => flPC pw rf plusAt val keep' U g' b (pos ++ [0]) c' r')
          (nodeRows plusAt val keep' k u u')).2.2 := by
  obtain ⟨e1, e2, hQ, hr⟩ := slotF_inj _ _ c r (img S) _ _ _ _ (QPBXTCFiber.tgt_sub _ _ _) (QPBXTCFiber.tgt_sub _ _ _)
    (QPBXTCFiber.tgt_sub _ _ _) (QPBXTCFiber.tgt_sub _ _ _) _ _ _ _ Q
    (fun c r => flPC_noMk pw rf plusAt val keep hW U g a _ c r)
    (fun c r => flPC_noMk pw rf plusAt val keep' hW U g' b _ c r) hI h
  exact ⟨⟨tgt_inj S _ _ _ hz hu e1, tgt_inj S _ _ _ hz' hu' e2, hQ⟩, hr⟩

include hW in
/-- **Decoding a unary node** of the gap-chained code (any kind, any two guides). -/
theorem flPC_un_inj (U : Finset ℤ) (g g' : Gd) (pos : List ℕ) (k : UKind L) (S : Finset (Fin L))
    (z z' u u' : Config L) (a b : LEx L) (Q : Prop)
    (hz : z ∈ labs S) (hz' : z' ∈ labs S) (hu : u ∈ labs S) (hu' : u' ∈ labs S)
    (hI : ∀ c r, (flPC pw rf plusAt val keep U g a (pos ++ [0]) c r).1 =
        (flPC pw rf plusAt val keep' U g' b (pos ++ [0]) c r).1 →
      Q ∧ (flPC pw rf plusAt val keep U g a (pos ++ [0]) c r).2.2 =
        (flPC pw rf plusAt val keep' U g' b (pos ++ [0]) c r).2.2)
    (c : ℤ) (r : ℤ → Bool)
    (h : (flPC pw rf plusAt val keep U g (.un k S z z' a) pos c r).1 =
      (flPC pw rf plusAt val keep' U g' (.un k S u u' b) pos c r).1) :
    z = u ∧ z' = u' ∧ Q ∧
      (flPC pw rf plusAt val keep U g (.un k S z z' a) pos c r).2.2 =
        (flPC pw rf plusAt val keep' U g' (.un k S u u' b) pos c r).2.2 := by
  rw [flPC, flPC] at h ⊢
  have hs := flPC_slot_inj pw rf hW plusAt val keep keep' U g g' pos k S z z' u u' a b Q hz hz' hu hu' hI c
  cases k with
  | conj T =>
      simp only [unP] at h ⊢
      obtain ⟨⟨e1, e2, hQ⟩, hr⟩ := hW.inj T U _ _ _ _ c r _ _ (z = u ∧ z' = u' ∧ Q)
        (fun r0 => slotF_shape _ _ _ _ _ _ _ _) (fun r0 => slotF_shape _ _ _ _ _ _ _ _)
        (fun r0 hh => hs r0 hh) h
      exact ⟨e1, e2, hQ, hr⟩
  | _ =>
      simp only [unP] at h ⊢
      obtain ⟨⟨e1, e2, hQ⟩, hr⟩ := hs r h
      exact ⟨e1, e2, hQ, hr⟩

include hW in
/-- **Decoding a word** of the gap-chained code (any two guides). -/
theorem flPC_word_inj (U : Finset ℤ) (g g' : Gd) (pos : List ℕ) (c0 : ℝ) (S0 : Finset (Fin L))
    (z0 z0' u0 u0' : Config L) (a0 b0 : LEx L) (m : ℕ) (S : Fin m → Finset (Fin L))
    (z z' u u' : Fin m → Config L) (as bs : Fin m → LEx L) (Q0 : Prop) (Q : Fin m → Prop)
    (hz0 : z0 ∈ labs S0) (hz0' : z0' ∈ labs S0) (hu0 : u0 ∈ labs S0) (hu0' : u0' ∈ labs S0)
    (hz : ∀ k, z k ∈ labs (S k)) (hz' : ∀ k, z' k ∈ labs (S k))
    (hu : ∀ k, u k ∈ labs (S k)) (hu' : ∀ k, u' k ∈ labs (S k))
    (hanch0 : QPBXW3.anch a0 = QPBXW3.anch b0) (hanch : ∀ k, QPBXW3.anch (as k) = QPBXW3.anch (bs k))
    (hr0 : rf (pos ++ [0]) a0 = rf (pos ++ [0]) b0)
    (hr : ∀ k : Fin m, rf (pos ++ [k.val + 1]) (as k) = rf (pos ++ [k.val + 1]) (bs k))
    (hI0 : ∀ c r, (flPC pw rf plusAt val keep U g a0 (pos ++ [0]) c r).1 =
        (flPC pw rf plusAt val keep' U g' b0 (pos ++ [0]) c r).1 →
      Q0 ∧ (flPC pw rf plusAt val keep U g a0 (pos ++ [0]) c r).2.2 =
        (flPC pw rf plusAt val keep' U g' b0 (pos ++ [0]) c r).2.2)
    (hIk : ∀ k c r, (flPC pw rf plusAt val keep U g (as k) (pos ++ [k.val + 1]) c r).1 =
        (flPC pw rf plusAt val keep' U g' (bs k) (pos ++ [k.val + 1]) c r).1 →
      Q k ∧ (flPC pw rf plusAt val keep U g (as k) (pos ++ [k.val + 1]) c r).2.2 =
        (flPC pw rf plusAt val keep' U g' (bs k) (pos ++ [k.val + 1]) c r).2.2)
    (c : ℤ) (r : ℤ → Bool)
    (h : (flPC pw rf plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r).1 =
      (flPC pw rf plusAt val keep' U g' (.word c0 S0 u0 u0' b0 m S u u' bs) pos c r).1) :
    z0 = u0 ∧ z0' = u0' ∧ Q0 ∧ z = u ∧ z' = u' ∧ (∀ k, Q k) ∧
      (flPC pw rf plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r).2.2 =
        (flPC pw rf plusAt val keep' U g' (.word c0 S0 u0 u0' b0 m S u u' bs) pos c r).2.2 := by
  rw [flPC_word, flPC_word] at h ⊢
  have hA : ancW c S0 b0 S bs = ancW c S0 a0 S as := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [ancW, Fin.cases_zero, hanch0]
    · simp only [ancW, Fin.cases_succ, hanch]
  have hR : rchWR rf pos S0 b0 S bs = rchWR rf pos S0 a0 S as := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [rchWR, Fin.cases_zero, hr0]
    · simp only [rchWR, Fin.cases_succ, hr]
  rw [hA, hR] at h ⊢
  simp only at h ⊢
  obtain ⟨hh, hs⟩ := List.append_inj h (by rw [hdrF_length, hdrF_length])
  have hsd := hdrF_inj g g' pos m hh
  have hE : edgeW (fun i => g'.side (pos ++ [i])) (rchWR rf pos S0 a0 S as) =
      edgeW (fun i => g.side (pos ++ [i])) (rchWR rf pos S0 a0 S as) := by
    funext j j'
    unfold edgeW
    by_cases hjj : j = j'
    · simp [hjj]
    · have hside : ∀ i : Fin (m + 1), i.val ≠ 0 →
          g'.side (pos ++ [i.val]) = g.side (pos ++ [i.val]) := by
        intro i hi
        obtain ⟨k, hk⟩ : ∃ k : Fin m, k.val + 1 = i.val := ⟨⟨i.val - 1, by omega⟩, by simp; omega⟩
        rw [← hk]
        exact (hsd k).symm
      rw [pbF_congr (fun i => g'.side (pos ++ [i])) (fun i => g.side (pos ++ [i])) j.val j'.val
        (fun h => hjj (Fin.ext h)) (hside j) (hside j')]
  rw [hE] at hs ⊢
  let Qj : Fin (m + 1) → Prop := fun j =>
    Fin.cases (z0 = u0 ∧ z0' = u0' ∧ Q0) (fun k => z k = u k ∧ z' k = u' k ∧ Q k) j
  have key := spineF_inj _ _ _ Qj
    (fun j c r => by
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [facPC, Fin.cases_zero]; rw [slotF_fst_length, slotF_fst_length]
      · simp only [facPC, Fin.cases_succ]; rw [collF_fst_length, collF_fst_length])
    (fun j c' r' hh => by
      revert hh
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [facPC, Fin.cases_zero, Qj]
        intro hh
        obtain ⟨e1, e2, hQ, hr⟩ := slotF_inj _ _ c' r' (img S0) _ _ _ _ (QPBXTCFiber.tgt_sub _ _ _)
          (QPBXTCFiber.tgt_sub _ _ _) (QPBXTCFiber.tgt_sub _ _ _) (QPBXTCFiber.tgt_sub _ _ _) _ _ _ _ Q0
          (fun c r => flPC_noMk pw rf plusAt val keep hW U g a0 _ c r)
          (fun c r => flPC_noMk pw rf plusAt val keep' hW U g' b0 _ c r) hI0 hh
        exact ⟨⟨tgt_inj _ _ _ _ hz0 hu0 e1, tgt_inj _ _ _ _ hz0' hu0' e2, hQ⟩, hr⟩
      · simp only [facPC, Fin.cases_succ, Qj]
        intro hh
        obtain ⟨e1, e2, hQ, hr⟩ := collF_inj _ _ _ _ c' r' (img (S k)) _ _ _ _ (QPBXTCFiber.tgt_sub _ _ _)
          (QPBXTCFiber.tgt_sub _ _ _) (QPBXTCFiber.tgt_sub _ _ _) (QPBXTCFiber.tgt_sub _ _ _) _ _ (Q k)
          (fun c r => flPC_noMk pw rf plusAt val keep hW U g (as k) _ c r)
          (fun c r => flPC_noMk pw rf plusAt val keep' hW U g' (bs k) _ c r) (hIk k) hh
        exact ⟨⟨tgt_inj _ _ _ _ (hz k) (hu k) e1, tgt_inj _ _ _ _ (hz' k) (hu' k) e2, hQ⟩, hr⟩)
    _ _ _ hs
  have hall : ∀ j, Qj j := fun j => key.1 j (mem_topoF _ _ j)
  have h0 := hall 0
  simp only [Qj, Fin.cases_zero] at h0
  have hk : ∀ k : Fin m, z k = u k ∧ z' k = u' k ∧ Q k := fun k => by
    have := hall k.succ
    simpa only [Qj, Fin.cases_succ] using this
  exact ⟨h0.1, h0.2.1, h0.2.2, funext fun k => (hk k).1, funext fun k => (hk k).2.1,
    fun k => (hk k).2.2, key.2⟩

end Dec
end QREBRotC
