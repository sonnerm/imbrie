import imbrie.QREBRot
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTCFiber
import imbrie.QPBXEncF
import imbrie.QPBXEncFInjDec
import imbrie.QPBXEncFInj
import imbrie.QPBXLabRec
import imbrie.QPBXR1
import imbrie.QPBXEncFRec
import imbrie.QPBXLabEnc
import imbrie.QPBXM2R
import imbrie.QPBXM3W

/-! # QREBRotInj · W1: decoding and rows of the gap-chained code

Round of 2026-12-09, item W1 of `QREB_workorder.md`. New file only.

The revised flows `flQ = flP chainP` differ from `flF` only at `conj` nodes. This file re-proves, for
`flQ`, the facts of the old encoder that the QA reduction reads:

* **CODE-INJ** (`flQ_inj_labelings`, `injQ_any`): two labellings of one shadow with equal pass 1
  along any two guides are equal. The new case is `conjQ_inj`: the `conj` block is
  `chain a ++ [entry port, slot node] ++ chain b`, each chain empty or one node, so the block splits
  by its first element (a port or a node) and `chainP_inj` gives the charges. Everything else is
  `QPBXEncFInjDec`/`QPBXEncFInj` verbatim at `flQ`.
* **REC** (`flQ_spec`): the two-pass trace, with `PS_chainP` in place of `PS_portsG`.
* **WORD** (`flQ_w`): the chain nodes are `.word` nodes without rows. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL QPBXW QPT2Cat QPT2Code QPBXT
open QPBXTC CLEx QPBXTCFiber QPBXEncF QPBXEncFInj QPBXLabRec QPBXR1

namespace QREBRot

variable {L : ℕ}

/-! ## 1. The `conj` block -/

theorem chainP_shape (c : ℤ) (A ch : Finset ℤ) :
    chainP c A ch = [] ∨ ∃ x, chainP c A ch = [x] ∧ isNode x = true :=
  chainL_shape _ _ _

theorem conjP_fst (T : Op L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → Pass) :
    (conjP chainP T U chI chO c r slot).1 =
      chainP c (ndS T) (chI ∩ (U ∩ ndS T)) ++ (slot (flipSet r (chI ∩ (U ∩ ndS T)))).1 ++
        chainP c (ndS T) (chO ∩ (U ∩ ndS T)) := rfl

theorem conjP_snd_snd (pw : Wr) (T : Op L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → Pass) :
    (conjP pw T U chI chO c r slot).2.2 =
      flipSet (slot (flipSet r (chI ∩ (U ∩ ndS T)))).2.2 (chO ∩ (U ∩ ndS T)) := rfl

/-- A list that is empty or one node, followed by a port, determines its first part. -/
theorem chain_head_eq (ca ca' : List Flow) (p p' : Flow) (rest rest' : List Flow)
    (hc : ca = [] ∨ ∃ x, ca = [x] ∧ isNode x = true)
    (hc' : ca' = [] ∨ ∃ x, ca' = [x] ∧ isNode x = true)
    (hp : isNode p = false) (hp' : isNode p' = false)
    (h : ca ++ p :: rest = ca' ++ p' :: rest') : ca = ca' ∧ p = p' ∧ rest = rest' := by
  rcases hc with rfl | ⟨x, rfl, hx⟩ <;> rcases hc' with rfl | ⟨x', rfl, hx'⟩
  · simpa using h
  · simp only [List.nil_append, List.singleton_append, List.cons.injEq] at h
    rw [h.1, hx'] at hp
    exact absurd hp (by simp)
  · simp only [List.nil_append, List.singleton_append, List.cons.injEq] at h
    rw [← h.1, hx] at hp'
    exact absurd hp' (by simp)
  · simp only [List.singleton_append, List.cons.injEq] at h
    exact ⟨by rw [h.1], h.2.1, h.2.2⟩

/-- **Decoding a gap-chained `conj` node**: fixed shape (chain, port, node, chain); the chains give
the charges. -/
theorem conjQ_inj (T : Op L) (U chI chO chI' chO' : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot slot' : (ℤ → Bool) → Pass) (Q : Prop)
    (hs : ∀ r0, ∃ p n, (slot r0).1 = [p, n] ∧ isNode p = false ∧ isNode n = true)
    (hs' : ∀ r0, ∃ p n, (slot' r0).1 = [p, n] ∧ isNode p = false ∧ isNode n = true)
    (hI : ∀ r0, (slot r0).1 = (slot' r0).1 → Q ∧ (slot r0).2.2 = (slot' r0).2.2)
    (h : (conjP chainP T U chI chO c r slot).1 = (conjP chainP T U chI' chO' c r slot').1) :
    Q ∧ (conjP chainP T U chI chO c r slot).2.2 = (conjP chainP T U chI' chO' c r slot').2.2 := by
  rw [conjP_fst, conjP_fst] at h
  rw [conjP_snd_snd, conjP_snd_snd]
  have ha := inter_sub_ndS T U chI
  have ha' := inter_sub_ndS T U chI'
  have hb := inter_sub_ndS T U chO
  have hb' := inter_sub_ndS T U chO'
  generalize chI ∩ (U ∩ ndS T) = a at h ha ⊢
  generalize chI' ∩ (U ∩ ndS T) = a' at h ha' ⊢
  generalize chO ∩ (U ∩ ndS T) = b at h hb ⊢
  generalize chO' ∩ (U ∩ ndS T) = b' at h hb' ⊢
  obtain ⟨p, n, hpn, hp, hn⟩ := hs (flipSet r a)
  obtain ⟨p', n', hpn', hp', hn'⟩ := hs' (flipSet r a')
  rw [hpn, hpn'] at h
  have h' : chainP c (ndS T) a ++ p :: (n :: chainP c (ndS T) b) =
      chainP c (ndS T) a' ++ p' :: (n' :: chainP c (ndS T) b') := by simpa using h
  obtain ⟨e1, e2, e3⟩ := chain_head_eq _ _ _ _ _ _ (chainP_shape _ _ _) (chainP_shape _ _ _) hp hp' h'
  obtain ⟨e4, e5⟩ := List.cons.inj e3
  have eA : a = a' := chainP_inj c _ _ _ ha ha' e1
  have eB : b = b' := chainP_inj c _ _ _ hb hb' e5
  subst eA eB
  have hsl : (slot (flipSet r a)).1 = (slot' (flipSet r a)).1 := by
    rw [hpn, hpn', e2, e4]
  obtain ⟨hQ, hrun⟩ := hI _ hsl
  exact ⟨hQ, by rw [hrun]⟩

/-! ## 2. Markers and lengths -/

section Enc
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

theorem chainP_noMk (c : ℤ) (A ch : Finset ℤ) : QPBXLab.mkO ∉ chainP c A ch := by
  intro hm
  rcases chainP_shape c A ch with h | ⟨x, h, hx⟩
  · rw [h] at hm; simp at hm
  · rw [h, List.mem_singleton] at hm
    rw [← hm] at hx
    simp [QPBXLab.mkO, isNode] at hx

/-- **No orientation marker at the top level of a pass.** -/
theorem flQ_noMk (U : Finset ℤ) (g : Gd) (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    QPBXLab.mkO ∉ (flQ plusAt val keep U g τ pos c r).1 := by
  cases τ with
  | opq e =>
      rw [flQ, flP]
      simp only [List.mem_singleton]
      exact fun h => QPBXLabInj.portOf_ne_mkO _ _ h.symm
  | un k S z z' a =>
      rw [flQ, flP]
      cases k with
      | conj T =>
          simp only [unP]
          rw [conjP_fst]
          simp only [List.mem_append, not_or]
          exact ⟨⟨chainP_noMk _ _ _, slotF_noMk _ _ _ _ _ _ _ _⟩, chainP_noMk _ _ _⟩
      | _ => exact slotF_noMk _ _ _ _ _ _ _ _
  | word c0 S0 z0 z0' a0 m S z z' as =>
      rw [flQ, flP_word]
      simp only [List.mem_append, not_or]
      exact ⟨hdrF_noMk _ _ _, QPBXLabInj.spineO_noMk _ _ _ _ _⟩

/-- **Both passes have the same top-level length.** -/
theorem flQ_len (U : Finset ℤ) (g : Gd) (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    (flQ plusAt val keep U g τ pos c r).1.length = (flQ plusAt val keep U g τ pos c r).2.1.length := by
  cases τ with
  | opq e => rw [flQ, flP]
  | un k S z z' a =>
      rw [flQ, flP]
      cases k with
      | conj T =>
          simp only [unP, conjP, List.length_append]
          rw [slotF_fst_length, slotF_snd_length]
      | _ => simp only [unP]; rw [slotF_fst_length, slotF_snd_length]
  | word c0 S0 z0 z0' a0 m S z z' as =>
      rw [flQ, flP_word]
      simp only [List.length_append]
      rw [QPBXLabInj.spineO_fst_length_snd]

end Enc

/-! ## 3. Decoding a unary node and a word -/

section Dec
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep keep' : SInfo L → KRow → Bool)

theorem flQ_slot_inj (U : Finset ℤ) (g g' : Gd) (pos : List ℕ) (k : UKind L) (S : Finset (Fin L))
    (z z' u u' : Config L) (a b : LEx L) (Q : Prop)
    (hz : z ∈ labs S) (hz' : z' ∈ labs S) (hu : u ∈ labs S) (hu' : u' ∈ labs S)
    (hI : ∀ c r, (flQ plusAt val keep U g a (pos ++ [0]) c r).1 =
        (flQ plusAt val keep' U g' b (pos ++ [0]) c r).1 →
      Q ∧ (flQ plusAt val keep U g a (pos ++ [0]) c r).2.2 =
        (flQ plusAt val keep' U g' b (pos ++ [0]) c r).2.2)
    (c : ℤ) (r : ℤ → Bool)
    (h : (slotF (g.ori pos) c r (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flQ plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z')).1 =
        (slotF (g'.ori pos) c r (img S) (tgt S u (slotPlus plusAt k)) (tgt S u' (slotPlus plusAt k))
          (fun c' r' => flQ plusAt val keep' U g' b (pos ++ [0]) c' r')
          (nodeRows plusAt val keep' k u u')).1) :
    (z = u ∧ z' = u' ∧ Q) ∧
      (slotF (g.ori pos) c r (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flQ plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z')).2.2 =
        (slotF (g'.ori pos) c r (img S) (tgt S u (slotPlus plusAt k)) (tgt S u' (slotPlus plusAt k))
          (fun c' r' => flQ plusAt val keep' U g' b (pos ++ [0]) c' r')
          (nodeRows plusAt val keep' k u u')).2.2 := by
  obtain ⟨e1, e2, hQ, hr⟩ := slotF_inj _ _ c r (img S) _ _ _ _ (QPBXTCFiber.tgt_sub _ _ _) (QPBXTCFiber.tgt_sub _ _ _)
    (QPBXTCFiber.tgt_sub _ _ _) (QPBXTCFiber.tgt_sub _ _ _) _ _ _ _ Q
    (fun c r => flQ_noMk plusAt val keep U g a _ c r)
    (fun c r => flQ_noMk plusAt val keep' U g' b _ c r) hI h
  exact ⟨⟨tgt_inj S _ _ _ hz hu e1, tgt_inj S _ _ _ hz' hu' e2, hQ⟩, hr⟩

/-- **Decoding a unary node** of the gap-chained code (any kind, any two guides). -/
theorem flQ_un_inj (U : Finset ℤ) (g g' : Gd) (pos : List ℕ) (k : UKind L) (S : Finset (Fin L))
    (z z' u u' : Config L) (a b : LEx L) (Q : Prop)
    (hz : z ∈ labs S) (hz' : z' ∈ labs S) (hu : u ∈ labs S) (hu' : u' ∈ labs S)
    (hI : ∀ c r, (flQ plusAt val keep U g a (pos ++ [0]) c r).1 =
        (flQ plusAt val keep' U g' b (pos ++ [0]) c r).1 →
      Q ∧ (flQ plusAt val keep U g a (pos ++ [0]) c r).2.2 =
        (flQ plusAt val keep' U g' b (pos ++ [0]) c r).2.2)
    (c : ℤ) (r : ℤ → Bool)
    (h : (flQ plusAt val keep U g (.un k S z z' a) pos c r).1 =
      (flQ plusAt val keep' U g' (.un k S u u' b) pos c r).1) :
    z = u ∧ z' = u' ∧ Q ∧
      (flQ plusAt val keep U g (.un k S z z' a) pos c r).2.2 =
        (flQ plusAt val keep' U g' (.un k S u u' b) pos c r).2.2 := by
  rw [flQ, flP, flP] at h ⊢
  have hs := flQ_slot_inj plusAt val keep keep' U g g' pos k S z z' u u' a b Q hz hz' hu hu' hI c
  cases k with
  | conj T =>
      simp only [unP] at h ⊢
      obtain ⟨⟨e1, e2, hQ⟩, hr⟩ := conjQ_inj T U _ _ _ _ c r _ _ (z = u ∧ z' = u' ∧ Q)
        (fun r0 => slotF_shape _ _ _ _ _ _ _ _) (fun r0 => slotF_shape _ _ _ _ _ _ _ _)
        (fun r0 hh => hs r0 hh) h
      exact ⟨e1, e2, hQ, hr⟩
  | _ =>
      simp only [unP] at h ⊢
      obtain ⟨⟨e1, e2, hQ⟩, hr⟩ := hs r h
      exact ⟨e1, e2, hQ, hr⟩

/-- **Decoding a word** of the gap-chained code (any two guides). -/
theorem flQ_word_inj (U : Finset ℤ) (g g' : Gd) (pos : List ℕ) (c0 : ℝ) (S0 : Finset (Fin L))
    (z0 z0' u0 u0' : Config L) (a0 b0 : LEx L) (m : ℕ) (S : Fin m → Finset (Fin L))
    (z z' u u' : Fin m → Config L) (as bs : Fin m → LEx L) (Q0 : Prop) (Q : Fin m → Prop)
    (hz0 : z0 ∈ labs S0) (hz0' : z0' ∈ labs S0) (hu0 : u0 ∈ labs S0) (hu0' : u0' ∈ labs S0)
    (hz : ∀ k, z k ∈ labs (S k)) (hz' : ∀ k, z' k ∈ labs (S k))
    (hu : ∀ k, u k ∈ labs (S k)) (hu' : ∀ k, u' k ∈ labs (S k))
    (hanch0 : QPBXW3.anch a0 = QPBXW3.anch b0) (hanch : ∀ k, QPBXW3.anch (as k) = QPBXW3.anch (bs k))
    (hr0 : reachF U a0 = reachF U b0) (hr : ∀ k, reachF U (as k) = reachF U (bs k))
    (hI0 : ∀ c r, (flQ plusAt val keep U g a0 (pos ++ [0]) c r).1 =
        (flQ plusAt val keep' U g' b0 (pos ++ [0]) c r).1 →
      Q0 ∧ (flQ plusAt val keep U g a0 (pos ++ [0]) c r).2.2 =
        (flQ plusAt val keep' U g' b0 (pos ++ [0]) c r).2.2)
    (hIk : ∀ k c r, (flQ plusAt val keep U g (as k) (pos ++ [k.val + 1]) c r).1 =
        (flQ plusAt val keep' U g' (bs k) (pos ++ [k.val + 1]) c r).1 →
      Q k ∧ (flQ plusAt val keep U g (as k) (pos ++ [k.val + 1]) c r).2.2 =
        (flQ plusAt val keep' U g' (bs k) (pos ++ [k.val + 1]) c r).2.2)
    (c : ℤ) (r : ℤ → Bool)
    (h : (flQ plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r).1 =
      (flQ plusAt val keep' U g' (.word c0 S0 u0 u0' b0 m S u u' bs) pos c r).1) :
    z0 = u0 ∧ z0' = u0' ∧ Q0 ∧ z = u ∧ z' = u' ∧ (∀ k, Q k) ∧
      (flQ plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r).2.2 =
        (flQ plusAt val keep' U g' (.word c0 S0 u0 u0' b0 m S u u' bs) pos c r).2.2 := by
  rw [flQ, flP_word, flP_word] at h ⊢
  have hA : ancW c S0 b0 S bs = ancW c S0 a0 S as := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [ancW, Fin.cases_zero, hanch0]
    · simp only [ancW, Fin.cases_succ, hanch]
  have hR : rchW U S0 b0 S bs = rchW U S0 a0 S as := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [rchW, Fin.cases_zero, hr0]
    · simp only [rchW, Fin.cases_succ, hr]
  rw [hA, hR] at h ⊢
  simp only at h ⊢
  obtain ⟨hh, hs⟩ := List.append_inj h (by rw [hdrF_length, hdrF_length])
  have hsd := hdrF_inj g g' pos m hh
  have hE : edgeW (fun i => g'.side (pos ++ [i])) (rchW U S0 a0 S as) =
      edgeW (fun i => g.side (pos ++ [i])) (rchW U S0 a0 S as) := by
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
      · simp only [facP, Fin.cases_zero]; rw [slotF_fst_length, slotF_fst_length]
      · simp only [facP, Fin.cases_succ]; rw [collF_fst_length, collF_fst_length])
    (fun j c' r' hh => by
      revert hh
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [facP, Fin.cases_zero, Qj]
        intro hh
        obtain ⟨e1, e2, hQ, hr⟩ := slotF_inj _ _ c' r' (img S0) _ _ _ _ (QPBXTCFiber.tgt_sub _ _ _)
          (QPBXTCFiber.tgt_sub _ _ _) (QPBXTCFiber.tgt_sub _ _ _) (QPBXTCFiber.tgt_sub _ _ _) _ _ _ _ Q0
          (fun c r => flQ_noMk plusAt val keep U g a0 _ c r)
          (fun c r => flQ_noMk plusAt val keep' U g' b0 _ c r) hI0 hh
        exact ⟨⟨tgt_inj _ _ _ _ hz0 hu0 e1, tgt_inj _ _ _ _ hz0' hu0' e2, hQ⟩, hr⟩
      · simp only [facP, Fin.cases_succ, Qj]
        intro hh
        obtain ⟨e1, e2, hQ, hr⟩ := collF_inj _ _ _ _ c' r' (img (S k)) _ _ _ _ (QPBXTCFiber.tgt_sub _ _ _)
          (QPBXTCFiber.tgt_sub _ _ _) (QPBXTCFiber.tgt_sub _ _ _) (QPBXTCFiber.tgt_sub _ _ _) _ _ (Q k)
          (fun c r => flQ_noMk plusAt val keep U g (as k) _ c r)
          (fun c r => flQ_noMk plusAt val keep' U g' (bs k) _ c r) (hIk k) hh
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

/-! ## 4. Pass 1 is injective on the labelings of one monomial, across guides -/

section Inj
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep keep' : SInfo L → KRow → Bool)

theorem opqQ_run (U : Finset ℤ) (g g' : Gd) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) (e : TEx L)
    (h : (flQ plusAt val keep U g (.opq e) pos c r).1 = (flQ plusAt val keep' U g' (.opq e) pos c r).1) :
    (flQ plusAt val keep U g (.opq e) pos c r).2.2 = (flQ plusAt val keep' U g' (.opq e) pos c r).2.2 := by
  rw [flQ, flP, flP] at h ⊢
  simp only [List.cons.injEq, and_true] at h
  simp only
  rw [portOf_inj c h]

theorem un_case_injQ (U : Finset ℤ) (k : UKind L) (S : Finset (Fin L)) (l : List (CLEx L))
    (IH : ∀ a ∈ l, ∀ a' ∈ l, ∀ (g g' : Gd) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      (flQ plusAt val keep U g (toL a) pos c r).1 = (flQ plusAt val keep' U g' (toL a') pos c r).1 →
        a = a' ∧ (flQ plusAt val keep U g (toL a) pos c r).2.2 =
          (flQ plusAt val keep' U g' (toL a') pos c r).2.2) :
    ∀ τ ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
      ∀ τ' ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
        ∀ (g g' : Gd) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
          (flQ plusAt val keep U g (toL τ) pos c r).1 = (flQ plusAt val keep' U g' (toL τ') pos c r).1 →
            τ = τ' ∧ (flQ plusAt val keep U g (toL τ) pos c r).2.2 =
              (flQ plusAt val keep' U g' (toL τ') pos c r).2.2 := by
  intro τ hτ τ' hτ' g g' pos c r h
  obtain ⟨w, hw, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  obtain ⟨w', hw', a', ha', rfl⟩ := QPBXLabInj.mem_unItems hτ'
  simp only [toL] at h ⊢
  obtain ⟨e1, e2, hQ, hr⟩ := flQ_un_inj plusAt val keep keep' U g g' pos k S w.1 w.2 w'.1 w'.2
    (toL a) (toL a') (a = a') (mem_pairs_labs hw).1 (mem_pairs_labs hw).2 (mem_pairs_labs hw').1
    (mem_pairs_labs hw').2 (fun c r hh => IH a ha a' ha' g g' (pos ++ [0]) c r hh) c r h
  refine ⟨?_, hr⟩
  have : w = w' := Prod.ext e1 e2
  subst this
  subst hQ
  rfl

/-- **Pass 1 of the gap-chained code is injective on the labelings of one monomial, whatever the
two guides.** -/
theorem flQ_inj_labelings (pl : PlanC L) (U : Finset ℤ) : ∀ (e : CEx L), ∀ τ ∈ labelingsC pl e,
    ∀ τ' ∈ labelingsC pl e, ∀ (g g' : Gd) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      (flQ plusAt val keep U g (toL τ) pos c r).1 = (flQ plusAt val keep' U g' (toL τ') pos c r).1 →
        τ = τ' ∧ (flQ plusAt val keep U g (toL τ) pos c r).2.2 =
          (flQ plusAt val keep' U g' (toL τ') pos c r).2.2
  | .tex e => by
      intro τ hτ τ' hτ' g g' pos c r h
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      subst hτ hτ'
      exact ⟨rfl, opqQ_run plusAt val keep keep' U g g' pos c r _ h⟩
  | .leaf k X => by
      intro τ hτ τ' hτ' g g' pos c r h
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      subst hτ hτ'
      exact ⟨rfl, opqQ_run plusAt val keep keep' U g g' pos c r _ h⟩
  | .res lg e n sh D => by
      intro τ hτ τ' hτ' g g' pos c r h
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      subst hτ hτ'
      exact ⟨rfl, opqQ_run plusAt val keep keep' U g g' pos c r _ h⟩
  | .pinch e => by
      simp only [labelingsC]
      exact un_case_injQ plusAt val keep keep' U _ _ _ (flQ_inj_labelings pl U e)
  | .offd e => by
      simp only [labelingsC]
      exact un_case_injQ plusAt val keep keep' U _ _ _ (flQ_inj_labelings pl U e)
  | .conj T e => by
      simp only [labelingsC]
      exact un_case_injQ plusAt val keep keep' U _ _ _ (flQ_inj_labelings pl U e)
  | .note m e => by
      simp only [labelingsC]
      split_ifs
      · intro τ hτ τ' hτ' g g' pos c r h
        simp only [List.mem_singleton] at hτ hτ'
        subst hτ hτ'
        exact ⟨rfl, opqQ_run plusAt val keep keep' U g g' pos c r _ h⟩
      · exact un_case_injQ plusAt val keep keep' U _ _ _ (flQ_inj_labelings pl U e)
  | .word c s m sh => by
      intro τ hτ τ' hτ' g g' pos c0 r h
      obtain ⟨w0, a0, z, z', as, hw0, ha0, hk, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
      obtain ⟨v0, b0, u, u', bs, hv0, hb0, hk', hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ'
      simp only [toL] at h ⊢
      obtain ⟨e0, e0', hQ0, ez, ez', hQk, hr⟩ := flQ_word_inj plusAt val keep keep' U g g' pos c _
        _ _ _ _ (toL a0) (toL b0) m _ z z' u u' (fun k => toL (as k)) (fun k => toL (bs k))
        (a0 = b0) (fun k => as k = bs k) (mem_pairs_labs hw0).1 (mem_pairs_labs hw0).2
        (mem_pairs_labs hv0).1 (mem_pairs_labs hv0).2 (fun k => (mem_pairs_labs (hk k)).1)
        (fun k => (mem_pairs_labs (hk k)).2) (fun k => (mem_pairs_labs (hk' k)).1)
        (fun k => (mem_pairs_labs (hk' k)).2)
        (QPBXLabInj.anch_labelingsC pl s _ ha0 _ hb0)
        (fun k => QPBXLabInj.anch_labelingsC pl (sh k) _ (has k) _ (hbs k))
        (reachF_labelingsC pl U s _ ha0 _ hb0)
        (fun k => reachF_labelingsC pl U (sh k) _ (has k) _ (hbs k))
        (fun c r hh => flQ_inj_labelings pl U s a0 ha0 b0 hb0 g g' _ c r hh)
        (fun k c r hh => flQ_inj_labelings pl U (sh k) _ (has k) _ (hbs k) g g' _ c r hh) c0 r h
      refine ⟨?_, hr⟩
      have e : w0 = v0 := Prod.ext e0 e0'
      subst e
      subst hQ0
      subst ez ez'
      have e' : as = bs := funext hQk
      subst e'
      rfl
  | .shell σ c κ0 p n nums cs => by
      intro τ hτ τ' hτ' g g' pos c0 r h
      obtain ⟨w0, a0, z, z', as, hw0, ha0, hk, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
      obtain ⟨v0, b0, u, u', bs, hv0, hb0, hk', hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ'
      simp only [toL] at h ⊢
      have h0 : (0 : Config L) ∈ labs (∅ : Finset (Fin L)) := by simp [labs]
      obtain ⟨-, -, hQ0, ez, ez', hQk, hr⟩ := flQ_word_inj plusAt val keep keep' U g g' pos 1 ∅ 0 0 0 0
        (.un (.shell σ c κ0 0 fun k => k.elim0) _ w0.1 w0.2 (toL a0))
        (.un (.shell σ c κ0 0 fun k => k.elim0) _ v0.1 v0.2 (toL b0)) n _ z z' u u'
        (fun k => toL (as k)) (fun k => toL (bs k))
        (w0.1 = v0.1 ∧ w0.2 = v0.2 ∧ a0 = b0)
        (fun k => as k = bs k) h0 h0 h0 h0 (fun k => (mem_pairs_labs (hk k)).1)
        (fun k => (mem_pairs_labs (hk k)).2) (fun k => (mem_pairs_labs (hk' k)).1)
        (fun k => (mem_pairs_labs (hk' k)).2)
        (by simp only [QPBXW3.anch]; rw [QPBXLabInj.anch_labelingsC pl p _ ha0 _ hb0])
        (fun k => QPBXLabInj.anch_labelingsC pl (cs k) _ (has k) _ (hbs k))
        (by simp only [reachF]; rw [reachF_labelingsC pl U p _ ha0 _ hb0])
        (fun k => reachF_labelingsC pl U (cs k) _ (has k) _ (hbs k))
        (fun c r hh => by
          obtain ⟨e1, e2, hQ, hr⟩ := flQ_un_inj plusAt val keep keep' U g g' _ _ _ w0.1 w0.2 v0.1
            v0.2 (toL a0) (toL b0) (a0 = b0) (mem_pairs_labs hw0).1 (mem_pairs_labs hw0).2
            (mem_pairs_labs hv0).1 (mem_pairs_labs hv0).2
            (fun c r hh => flQ_inj_labelings pl U p a0 ha0 b0 hb0 g g' _ c r hh) c r hh
          exact ⟨⟨e1, e2, hQ⟩, hr⟩)
        (fun k c r hh => flQ_inj_labelings pl U (cs k) _ (has k) _ (hbs k) g g' _ c r hh) c0 r h
      refine ⟨?_, hr⟩
      obtain ⟨e0, e0', hab⟩ := hQ0
      have e : w0 = v0 := Prod.ext e0 e0'
      subst e
      subst hab
      subst ez ez'
      have e' : as = bs := funext hQk
      subst e'
      rfl

/-- **CODE-INJ for the gap-chained code**: two labelings of one monomial with equal two-pass codes
along ANY two guides are equal. -/
theorem injQ_any (pl : PlanC L) (e : CEx L) (τ τ' : CLEx L) (hτ : τ ∈ labelingsC pl e)
    (hτ' : τ' ∈ labelingsC pl e) (U : Finset ℤ) (g g' : Gd) (q : ℤ)
    (h2 : (flQ plusAt val keep U g (toL τ) [] q fun _ => false).1 ++
        QPBXLab.revL (flQ plusAt val keep U g (toL τ) [] q fun _ => false).2.1 =
      (flQ plusAt val keep' U g' (toL τ') [] q fun _ => false).1 ++
        QPBXLab.revL (flQ plusAt val keep' U g' (toL τ') [] q fun _ => false).2.1) : τ = τ' := by
  have hl := congrArg List.length h2
  simp only [List.length_append, QPBXLabInj.length_revL] at hl
  have l1 := flQ_len plusAt val keep U g (toL τ) [] q (fun _ => false)
  have l2 := flQ_len plusAt val keep' U g' (toL τ') [] q (fun _ => false)
  have hP : (flQ plusAt val keep U g (toL τ) [] q fun _ => false).1.length =
      (flQ plusAt val keep' U g' (toL τ') [] q fun _ => false).1.length := by omega
  obtain ⟨hP1, -⟩ := List.append_inj h2 hP
  exact (flQ_inj_labelings plusAt val keep keep' pl U e τ hτ τ' hτ' g g' [] q
    (fun _ => false) hP1).1

end Inj

/-! ## 5. Rows: the two-pass trace, and word-only flows -/

section Fl
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
open QPBXEncFRec QPBXLab QPBXM2R QPBXM3W

theorem unQ_cl (k : UKind L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → Pass) (hCl : Cl L r)
    (hs : ∀ r0, Cl L r0 → Cl L (slot r0).2.2) : Cl L (unP chainP k U chI chO c r slot).2.2 := by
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

theorem PS_unQ (k : UKind L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → Pass) (X : List KRow) (hCl : Cl L r)
    (hs : ∀ r0, Cl L r0 → PS (slot r0).1 (slot r0).2.1 c r0 (slot r0).2.2 X) :
    PS (unP chainP k U chI chO c r slot).1 (unP chainP k U chI chO c r slot).2.1 c r
      (unP chainP k U chI chO c r slot).2.2 X := by
  cases k with
  | conj T =>
      unfold unP conjP
      simp only
      have hA : chI ∩ (U ∩ ndS T) ⊆ ndS T := fun x hx =>
        (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
      have hB : chO ∩ (U ∩ ndS T) ⊆ ndS T := fun x hx =>
        (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
      have h1 := hs _ (cl_flip hCl (hA.trans (ndS_sub T)))
      have h2 := PS_append (PS_append (PS_chainP c _ _ hA r) h1) (PS_chainP c _ _ hB _)
      simpa using h2
  | _ => exact hs r hCl

theorem flQ_cl (U : Finset ℤ) (g : Gd) : ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
    Cl L r → Cl L (flQ plusAt val keep U g τ pos c r).2.2
  | .opq e, pos, _, _, h => by
      rw [flQ, flP]
      exact cl_flip h fun x hx => ndS_sub _ (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
  | .un k S z z' a, pos, c, r, h => by
      rw [flQ, flP]
      exact unQ_cl k U _ _ c r _ h fun r0 h0 =>
        slotF_cl _ c r0 (img S) _ _ _ _ (img_sub_univ S) h0
          (fun c' r1 h1 => flQ_cl U g a _ c' r1 h1)
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r, h => by
      rw [flQ, flP]
      simp only
      refine spineO_cl _ _ ?_ _ _ _ h
      intro j c' r' h'
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.cases_zero]
        exact slotF_cl _ c' r' (img S0) _ _ _ _ (img_sub_univ S0) h'
          (fun c'' r1 h1 => flQ_cl U g a0 _ c'' r1 h1)
      · simp only [Fin.cases_succ]
        exact collF_cl _ _ c' r' (img (S k)) _ _ _ (img_sub_univ _) (jump_sub g _ (S k) (as k)) h'
          (fun c'' r1 h1 => flQ_cl U g (as k) _ c'' r1 h1)

/-- **The two-pass trace of the gap-chained code along ANY guide**: the rows of the two passes are a
permutation of `keptRowsOf`, and pass 2 reversed restores the label. -/
theorem flQ_spec (U : Finset ℤ) (g : Gd) : ∀ (τ : LEx L), LOK τ →
    ∀ (pos : List ℕ) (c : ℤ) (r : ℤ → Bool), Cl L r →
      PS (flQ plusAt val keep U g τ pos c r).1 (flQ plusAt val keep U g τ pos c r).2.1 c r
        (flQ plusAt val keep U g τ pos c r).2.2 (keptRowsOf plusAt val keep τ)
  | .opq e, _, pos, c, r, _ => by
      have h : keptRowsOf plusAt val keep (.opq e) = [] := by simp [keptRowsOf, shellRows]
      rw [h, flQ, flP]
      exact PS_portOf c _ r
  | .un k S z z' a, hl, pos, c, r, hr => by
      rw [keptRowsOf_un, flQ, flP]
      refine PS_unQ k U _ _ c r _ _ hr fun r0 h0 => ?_
      refine PS_slotF (g.ori pos) c r0 (img S) _ _ _ _ _ _ (img_sub_univ S) h0
        (fun c' r1 h1 => flQ_spec U g a hl.2 _ c' r1 h1) ?_ ?_
      · intro c' s hs1 hs2 hs3
        cases k with
        | shell σ c0 κ n cs =>
            obtain ⟨hS, hσ⟩ := hl.1
            subst hS
            exact shell_rows plusAt val keep σ hσ z z' r0 _ h0
              (flQ_cl plusAt val keep U g a _ c' _
                (cl_flip h0 ((chargeOf_sub _ _ _).trans (img_sub_univ σ.S))))
              s c' hs1 hs2 hs3
        | _ => rfl
      · intro c' s hs1 hs2 hs3
        cases k with
        | shell σ c0 κ n cs =>
            obtain ⟨hS, hσ⟩ := hl.1
            subst hS
            exact shell_rows plusAt val keep σ hσ z z' _ r0
              (flQ_cl plusAt val keep U g a _ c' _
                (cl_flip h0 ((chargeOf_sub _ _ _).trans (img_sub_univ σ.S)))) h0
              s c' hs1 hs2 hs3
        | _ => rfl
  | .word c0 S0 z0 z0' a0 m S z z' as, hl, pos, c, r, hr => by
      rw [keptRowsOf_word, ← facRows_flatten, flQ, flP]
      simp only
      refine PS_perm (PS_append (PS_empties _ (hdrF_empties g pos m) c r)
        (PS_perm (spineO_ps _ _ (facRows plusAt val keep a0 as) ?_ ?_ _ c r hr)
          (mem_perm_flatten _ (topoF_perm _ _)))) (by simp)
      · intro j c' r' h'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cases_zero, facRows]
          have := PS_slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flQ plusAt val keep U g a0 (pos ++ [0]) c'' r'')
            (fun _ => []) (keptRowsOf plusAt val keep a0) [] (img_sub_univ _) h'
            (fun c'' r1 h1 => flQ_spec U g a0 hl.1 _ c'' r1 h1)
            (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
          rwa [List.append_nil] at this
        · simp only [Fin.cases_succ, facRows]
          exact PS_collF _ _ c' r' (img (S k)) _ _ _ _ (img_sub_univ _)
            (jump_sub g _ (S k) (as k)) h'
            (fun c'' r1 h1 => flQ_spec U g (as k) (hl.2 k) _ c'' r1 h1)
      · intro j c' r' h'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cases_zero]
          exact slotF_cl _ c' r' (img S0) _ _ _ _ (img_sub_univ S0) h'
            (fun c'' r1 h1 => flQ_cl plusAt val keep U g a0 _ c'' r1 h1)
        · simp only [Fin.cases_succ]
          exact collF_cl _ _ c' r' (img (S k)) _ _ _ (img_sub_univ _) (jump_sub g _ (S k) (as k)) h'
            (fun c'' r1 h1 => flQ_cl plusAt val keep U g (as k) _ c'' r1 h1)

theorem allW_chainL (G : ℤ → Finset ℤ) : ∀ (ms : List ℤ) (p : ℤ), AllW (chainL G p ms)
  | [], _ => allW_nil
  | m :: ms, p => by
      rw [chainL]
      refine allW_cons (QPBXW3.WordFlow.node _ _ _ ?_) allW_nil
      exact allW_cons (portOf_w _ _) (allW_chainL G ms m)

theorem allW_chainP (c : ℤ) (A ch : Finset ℤ) : AllW (chainP c A ch) := allW_chainL _ _ _

/-- **WORD-Q**: the gap-chained flows are word-only. -/
theorem flQ_w (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      AllW (flQ plusAt val keep U g τ pos c r).1 ∧ AllW (flQ plusAt val keep U g τ pos c r).2.1
  | .opq _, _, _, _ => by
      rw [flQ, flP]
      exact ⟨allW_cons (portOf_w _ _) allW_nil, allW_cons (portOf_w _ _) allW_nil⟩
  | .un k S z z' a, pos, c, r => by
      rw [flQ, flP]
      have hs := fun r0 => slotF_w (g.ori pos) c r0 (img S)
        (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
        (fun c' r' => flQ plusAt val keep U g a (pos ++ [0]) c' r')
        (nodeRows plusAt val keep k z z')
        (fun c' r' => flQ_w U g a _ c' r')
      cases k with
      | conj T =>
          unfold unP conjP
          simp only
          exact ⟨allW_append (allW_append (allW_chainP _ _ _) (hs _).1) (allW_chainP _ _ _),
            allW_append (allW_append (allW_chainP _ _ _) (hs _).2) (allW_chainP _ _ _)⟩
      | _ => exact hs r
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flQ, flP]
      simp only
      refine ⟨allW_append (allW_hdrF _ _ _) (QPBXLab.spineO_w _ _ ?_ _ c r).1,
        allW_append (allW_hdrF _ _ _) (QPBXLab.spineO_w _ _ ?_ _ c r).2⟩
      all_goals
        intro j c' r'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cases_zero]
          exact slotF_w _ _ _ _ _ _ _ _ fun c'' r'' => flQ_w U g a0 _ c'' r''
        · simp only [Fin.cases_succ]
          unfold collF
          simp only
          have hs := slotF_w (g.ori (pos ++ [k.val + 1])) c'
            (flipSet r' (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k)))) (img (S k))
            (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flQ plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'')
            (fun _ => []) (fun c'' r'' => flQ_w U g (as k) _ c'' r'')
          exact ⟨allW_append (allW_append (allW_cons (portOf_w _ _) allW_nil) hs.1)
              (allW_cons (portOf_w _ _) allW_nil),
            allW_append (allW_append (allW_cons (portOf_w _ _) allW_nil) hs.2)
              (allW_cons (portOf_w _ _) allW_nil)⟩

end Fl

end QREBRot
