import imbrie.QPBXEncF
import imbrie.QPBXLabInjDec
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTCFiber

/-! # QPBXEncFInjDec · the guide-free decoder of pass 1 of `toTermF` (package CODE-INJ-F, part 1)

Round of 2026-12-08, package **CODE-INJ-F**; design `BX_workorder11_enccf.md` §2.2. No existing file
is edited.

**The decoder never reads the guide.** Two labelings `τ, τ'` encoded along two ARBITRARY guides
`g, g'`, from the same cursor and the same running label, with equal pass 1, have equal labels and
leave equal running labels. The point is that every charge a guide chooses is itself written into
the code, so the running label at every node is read off the code, whatever guide produced it:

* an opaque leaf writes one port `portOf c ch` (`portOf` is injective, `QPBXTCFiber.portOf_inj`);
* a `conj T` writes `portsG a ++ [entry port, slot node] ++ portsG b`; the number of ports depends on
  the guide, but the slot node is the only `node` in that list, so the list splits at it
  (`split_node`), and `portsG c (ndS T)` is injective on charges inside `ndS T` (`portsG_inj`: the
  groups are recovered as a finset, and the charge is their union);
* a colleague writes `[jump, entry port, slot node, jump]` (fixed length, `collF_inj`);
* a word writes the side header (`mkA`/`mkB`, offsets 2/3: distinct from each other and from the
  orientation marker `mkO`, offset 1), which gives the side bits on the colleagues
  (`hdrF_inj`); the visiting order `topoF` reads only those side bits (`pbF_congr`: the seed's own
  side bit never matters), the reaches and the anchors, so it is the same on both sides once
  reaches and anchors agree (label-free, `QPBXEncFInjLab`);
* a slot node: the marker `mkO` gives the orientation (`mkO` never occurs at the top level of a
  pass, `flF_noMk`), the entry port gives the first oriented target against the (common) running
  label, the child is decoded with a common label, and the exit port gives the second target
  (`slotF_inj`, the clone of `QPBXLabInj.slotO_inj` with the orientation a free bit).

Main results: `slotF_inj`, `conjF_inj`, `collF_inj`, `spineF_inj`, `flF_un_inj`, `flF_word_inj`,
and `flF_noMk`, `flF_len`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPBXW QPT2Cat QPT2Code QPBXT
open QPBXTCFiber QPBXEncF

namespace QPBXEncFInj

variable {L : ℕ}

/-! ## 1. Nodes, markers, ports -/

/-- A flow is a node (not a port). -/
def isNode : Flow → Bool
  | .node _ _ _ _ => true
  | .port _ _ => false

theorem portOf_isNode (c : ℤ) (ch : Finset ℤ) : isNode (portOf c ch) = false := by
  unfold portOf
  split_ifs <;> rfl

theorem mkA_ne_mkO : mkA ≠ QPBXLab.mkO := by simp [mkA, QPBXLab.mkO]

theorem mkB_ne_mkO : mkB ≠ QPBXLab.mkO := by simp [mkB, QPBXLab.mkO]

/-- **Splitting at the first node.** -/
theorem split_node : ∀ (l1 l1' : List Flow) (x x' : Flow) (l2 l2' : List Flow),
    (∀ y ∈ l1, isNode y = false) → (∀ y ∈ l1', isNode y = false) → isNode x = true →
    isNode x' = true → l1 ++ x :: l2 = l1' ++ x' :: l2' → l1 = l1' ∧ x = x' ∧ l2 = l2'
  | [], [], x, x', l2, l2', _, _, _, _, h => by simpa using h
  | [], y :: l1', x, x', l2, l2', _, h1', hx, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [h.1, h1' y List.mem_cons_self] at hx
      exact absurd hx (by simp)
  | y :: l1, [], x, x', l2, l2', h1, _, _, hx', h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [← h.1, h1 y List.mem_cons_self] at hx'
      exact absurd hx' (by simp)
  | y :: l1, y' :: l1', x, x', l2, l2', h1, h1', hx, hx', h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨e1, e2, e3⟩ := split_node l1 l1' x x' l2 l2'
        (fun z hz => h1 z (List.mem_cons_of_mem _ hz)) (fun z hz => h1' z (List.mem_cons_of_mem _ hz))
        hx hx' h.2
      exact ⟨by rw [h.1, e1], e2, e3⟩

theorem mem_grp_sub {A ch G : Finset ℤ} (h : G ∈ grp A ch) : G ⊆ ch := by
  unfold grp at h
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
  exact Finset.filter_subset _ _

theorem self_mem_grp {A ch : Finset ℤ} {x : ℤ} (hx : x ∈ ch) (hA : x ∈ A) :
    ∃ G ∈ grp A ch, x ∈ G := by
  refine ⟨ch.filter fun y => sameRun A x y, Finset.mem_image.2 ⟨x, hx, rfl⟩, ?_⟩
  refine Finset.mem_filter.2 ⟨hx, fun w h1 h2 => ?_⟩
  rw [min_self] at h1
  rw [max_self] at h2
  rwa [le_antisymm h2 h1]

/-- **The split ports determine the charge** (inside `A`), whatever the number of groups. -/
theorem portsG_inj (c : ℤ) (A a a' : Finset ℤ) (ha : a ⊆ A) (ha' : a' ⊆ A)
    (h : portsG c A a = portsG c A a') : a = a' := by
  unfold portsG at h
  have h1 := List.map_injective_iff.2 (fun x y hxy => portOf_inj c hxy) h
  have h2 : grp A a = grp A a' := by
    ext G
    rw [← Finset.mem_toList, h1, Finset.mem_toList]
  ext x
  constructor
  · intro hx
    obtain ⟨G, hG, hxG⟩ := self_mem_grp hx (ha hx)
    rw [h2] at hG
    exact mem_grp_sub hG hxG
  · intro hx
    obtain ⟨G, hG, hxG⟩ := self_mem_grp hx (ha' hx)
    rw [← h2] at hG
    exact mem_grp_sub hG hxG

theorem portsG_isNode (c : ℤ) (A ch : Finset ℤ) : ∀ y ∈ portsG c A ch, isNode y = false := by
  intro y hy
  obtain ⟨G, -, rfl⟩ := List.mem_map.1 hy
  exact portOf_isNode _ _

theorem portsG_noMk (c : ℤ) (A ch : Finset ℤ) : QPBXLab.mkO ∉ portsG c A ch := by
  intro hy
  obtain ⟨G, -, hG⟩ := List.mem_map.1 hy
  exact QPBXLabInj.portOf_ne_mkO _ _ hG

/-! ## 2. One slot, with the orientation a free bit -/

section Slot

theorem slotF_fst (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    (slotF o c r W T T' inner rows).1 =
      [portOf c (chargeOf r W (if o then T' else T)),
        .node ((if h : W.Nonempty then W.min' h else c) - c) .word
          ((if o then [QPBXLab.mkO] else []) ++
            (inner (if h : W.Nonempty then W.min' h else c)
              (flipSet r (chargeOf r W (if o then T' else T)))).1 ++
            [portOf (if h : W.Nonempty then W.min' h else c)
              (chargeOf (inner (if h : W.Nonempty then W.min' h else c)
                (flipSet r (chargeOf r W (if o then T' else T)))).2.2 W
                (if o then T else T'))])
          (if o then [] else rows (if h : W.Nonempty then W.min' h else c))] := rfl

theorem slotF_snd_snd (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    (slotF o c r W T T' inner rows).2.2 =
      flipSet (inner (if h : W.Nonempty then W.min' h else c)
          (flipSet r (chargeOf r W (if o then T' else T)))).2.2
        (chargeOf (inner (if h : W.Nonempty then W.min' h else c)
          (flipSet r (chargeOf r W (if o then T' else T)))).2.2 W
          (if o then T else T')) := rfl

theorem slotF_fst_length (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    (slotF o c r W T T' inner rows).1.length = 2 := rfl

theorem slotF_snd_length (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    (slotF o c r W T T' inner rows).2.1.length = 2 := rfl

/-- The pass-1 list of a slot is a port and a node. -/
theorem slotF_shape (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    ∃ p n, (slotF o c r W T T' inner rows).1 = [p, n] ∧ isNode p = false ∧ isNode n = true :=
  ⟨_, _, slotF_fst o c r W T T' inner rows, portOf_isNode _ _, rfl⟩

theorem slotF_noMk (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    QPBXLab.mkO ∉ (slotF o c r W T T' inner rows).1 := by
  rw [slotF_fst]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨fun h => QPBXLabInj.portOf_ne_mkO _ _ h.symm, fun h => by simp [QPBXLab.mkO] at h⟩

/-- **Decoding one slot** (orientations `o`, `o'` free: the marker decides them). -/
theorem slotF_inj (o o' : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' U U' : Finset ℤ)
    (hT : T ⊆ W) (hT' : T' ⊆ W) (hU : U ⊆ W) (hU' : U' ⊆ W)
    (inner inner' : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (rows rows' : ℤ → List (ℕ × ℤ × ℕ)) (Q : Prop)
    (hn : ∀ c r, QPBXLab.mkO ∉ (inner c r).1) (hn' : ∀ c r, QPBXLab.mkO ∉ (inner' c r).1)
    (hI : ∀ c r, (inner c r).1 = (inner' c r).1 → Q ∧ (inner c r).2.2 = (inner' c r).2.2)
    (h : (slotF o c r W T T' inner rows).1 = (slotF o' c r W U U' inner' rows').1) :
    T = U ∧ T' = U' ∧ Q ∧
      (slotF o c r W T T' inner rows).2.2 = (slotF o' c r W U U' inner' rows').2.2 := by
  rw [slotF_fst, slotF_fst] at h
  obtain ⟨hp, hmk, hk, hp2⟩ := QPBXLabInj.slot_eq_aux _ _ _ _ _ _ _ _ _ _ _ (hn _ _) (hn' _ _)
    (by cases o <;> simp) (by cases o' <;> simp) h
  have ho : o = o' := by
    revert hmk
    cases o <;> cases o' <;> simp [QPBXLab.mkO]
  subst ho
  have hsub : ∀ (o : Bool) (X Y : Finset ℤ), X ⊆ W → Y ⊆ W → (if o then X else Y) ⊆ W := by
    intro o X Y hX hY; cases o <;> simpa
  rw [slotF_snd_snd, slotF_snd_snd]
  generalize (if h : W.Nonempty then W.min' h else c) = c' at hk hp2 ⊢
  have hA := eq_of_chargeOf r W _ _ (hsub o T' T hT' hT) (hsub o U' U hU' hU) (portOf_inj c hp)
  rw [← hA] at hk hp2 ⊢
  obtain ⟨hQ, hrun⟩ := hI _ _ hk
  rw [← hrun] at hp2 ⊢
  have hB := eq_of_chargeOf _ W _ _ (hsub o T T' hT hT') (hsub o U U' hU hU') (portOf_inj c' hp2)
  rw [← hB]
  refine ⟨?_, ?_, hQ, rfl⟩ <;> cases o <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hA hB <;>
    assumption

end Slot

/-! ## 3. `conj`, colleagues, header, spine -/

section Parts

theorem conjF_fst (T : Op L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) :
    (conjF T U chI chO c r slot).1 =
      portsG c (ndS T) (chI ∩ (U ∩ ndS T)) ++ (slot (flipSet r (chI ∩ (U ∩ ndS T)))).1 ++
        portsG c (ndS T) (chO ∩ (U ∩ ndS T)) := rfl

theorem conjF_snd_snd (T : Op L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) :
    (conjF T U chI chO c r slot).2.2 =
      flipSet (slot (flipSet r (chI ∩ (U ∩ ndS T)))).2.2 (chO ∩ (U ∩ ndS T)) := rfl

theorem inter_sub_ndS (T : Op L) (U ch : Finset ℤ) : ch ∩ (U ∩ ndS T) ⊆ ndS T :=
  fun _ hx => (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2

/-- **Decoding a `conj` node**: the slot node splits the list; the split ports give the charges. -/
theorem conjF_inj (T : Op L) (U chI chO chI' chO' : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot slot' : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (Q : Prop)
    (hs : ∀ r0, ∃ p n, (slot r0).1 = [p, n] ∧ isNode p = false ∧ isNode n = true)
    (hs' : ∀ r0, ∃ p n, (slot' r0).1 = [p, n] ∧ isNode p = false ∧ isNode n = true)
    (hI : ∀ r0, (slot r0).1 = (slot' r0).1 → Q ∧ (slot r0).2.2 = (slot' r0).2.2)
    (h : (conjF T U chI chO c r slot).1 = (conjF T U chI' chO' c r slot').1) :
    Q ∧ (conjF T U chI chO c r slot).2.2 = (conjF T U chI' chO' c r slot').2.2 := by
  rw [conjF_fst, conjF_fst] at h
  rw [conjF_snd_snd, conjF_snd_snd]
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
  have h' : (portsG c (ndS T) a ++ [p]) ++ n :: portsG c (ndS T) b =
      (portsG c (ndS T) a' ++ [p']) ++ n' :: portsG c (ndS T) b' := by simpa using h
  have hpa : ∀ y ∈ portsG c (ndS T) a ++ [p], isNode y = false := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact portsG_isNode _ _ _ y hy
    · rw [List.mem_singleton.1 hy]; exact hp
  have hpa' : ∀ y ∈ portsG c (ndS T) a' ++ [p'], isNode y = false := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact portsG_isNode _ _ _ y hy
    · rw [List.mem_singleton.1 hy]; exact hp'
  obtain ⟨e1, e2, e3⟩ := split_node _ _ _ _ _ _ hpa hpa' hn hn' h'
  obtain ⟨e4, e5⟩ := List.append_inj' e1 rfl
  have eA : a = a' := portsG_inj c _ _ _ ha ha' e4
  have eB : b = b' := portsG_inj c _ _ _ hb hb' e3
  subst eA eB
  have e5' : p = p' := by simpa using e5
  have hsl : (slot (flipSet r a)).1 = (slot' (flipSet r a)).1 := by
    rw [hpn, hpn', e5', e2]
  obtain ⟨hQ, hrun⟩ := hI _ hsl
  exact ⟨hQ, by rw [hrun]⟩

theorem collF_fst (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) :
    (collF o j c r W T T' inner).1 =
      portOf c j :: ((slotF o c (flipSet r j) W T T' inner fun _ => []).1 ++ [portOf c j]) := rfl

theorem collF_snd_snd (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) :
    (collF o j c r W T T' inner).2.2 =
      flipSet (slotF o c (flipSet r j) W T T' inner fun _ => []).2.2 j := rfl

theorem collF_fst_length (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) :
    (collF o j c r W T T' inner).1.length = 4 := rfl

/-- **Decoding a colleague**: the jump, then the slot. -/
theorem collF_inj (o o' : Bool) (j j' : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W T T' U U' : Finset ℤ)
    (hT : T ⊆ W) (hT' : T' ⊆ W) (hU : U ⊆ W) (hU' : U' ⊆ W)
    (inner inner' : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (Q : Prop)
    (hn : ∀ c r, QPBXLab.mkO ∉ (inner c r).1) (hn' : ∀ c r, QPBXLab.mkO ∉ (inner' c r).1)
    (hI : ∀ c r, (inner c r).1 = (inner' c r).1 → Q ∧ (inner c r).2.2 = (inner' c r).2.2)
    (h : (collF o j c r W T T' inner).1 = (collF o' j' c r W U U' inner').1) :
    T = U ∧ T' = U' ∧ Q ∧ (collF o j c r W T T' inner).2.2 = (collF o' j' c r W U U' inner').2.2 := by
  rw [collF_fst, collF_fst] at h
  have h1 := List.cons.inj h
  have hj : j = j' := portOf_inj c h1.1
  subst hj
  obtain ⟨h2, -⟩ := List.append_inj h1.2 (by rw [slotF_fst_length, slotF_fst_length])
  obtain ⟨e1, e2, hQ, hr⟩ := slotF_inj o o' c (flipSet r j) W T T' U U' hT hT' hU hU' inner inner'
    _ _ Q hn hn' hI h2
  refine ⟨e1, e2, hQ, ?_⟩
  rw [collF_snd_snd, collF_snd_snd, hr]

/-- **The side header gives the side bits of the colleagues.** -/
theorem hdrF_inj (g g' : Gd) (pos : List ℕ) (m : ℕ) (h : hdrF g pos m = hdrF g' pos m) :
    ∀ k : Fin m, g.side (pos ++ [k.val + 1]) = g'.side (pos ++ [k.val + 1]) := by
  intro k
  have := congrFun (List.ofFn_inj.1 h) k
  revert this
  cases g.side (pos ++ [k.val + 1]) <;> cases g'.side (pos ++ [k.val + 1]) <;> simp [mkA, mkB]

theorem hdrF_length (g : Gd) (pos : List ℕ) (m : ℕ) : (hdrF g pos m).length = m := by
  simp [hdrF]

theorem hdrF_noMk (g : Gd) (pos : List ℕ) (m : ℕ) : QPBXLab.mkO ∉ hdrF g pos m := by
  intro h
  obtain ⟨k, hk⟩ := List.mem_ofFn.1 h
  revert hk
  split_ifs
  · exact mkB_ne_mkO
  · exact mkA_ne_mkO

/-- **The seed's own side bit never matters**: the product order reads side bits only at
distinct, nonzero factors... and at the seed only through the other factor. -/
theorem pbF_congr (sd sd' : ℕ → Bool) (j j' : ℕ) (hne : j ≠ j')
    (hj : j ≠ 0 → sd j = sd' j) (hj' : j' ≠ 0 → sd j' = sd' j') :
    pbF sd j j' = pbF sd' j j' := by
  unfold pbF
  by_cases h0 : j = 0
  · subst h0
    simp [hj' (Ne.symm hne)]
  · by_cases h0' : j' = 0
    · simp [h0, h0', hj h0]
    · simp [h0, h0', hj h0, hj' h0']

theorem mem_topoAux {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) :
    ∀ (f : ℕ) (rest : List (Fin k)) (x : Fin k), x ∈ rest → x ∈ topoAux e a f rest
  | 0, rest, x, hx => by simpa [topoAux] using hx
  | f + 1, rest, x, hx => by
      simp only [topoAux]
      split
      · exact hx
      · rename_i j _
        by_cases hxj : x = j
        · subst hxj
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_topoAux e a f _ x ((List.mem_erase_of_ne hxj).2 hx))

/-- **Every factor is visited.** -/
theorem mem_topoF {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) (x : Fin k) :
    x ∈ topoF e a :=
  mem_topoAux e a k _ x (List.mem_finRange x)

/-- **Decoding a spine** (factor lengths equal on both sides, not fixed). -/
theorem spineF_inj {m : ℕ}
    (g g' : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (a : Fin m → ℤ) (Q : Fin m → Prop)
    (hL : ∀ k c r, (g k c r).1.length = (g' k c r).1.length)
    (hI : ∀ k c r, (g k c r).1 = (g' k c r).1 → Q k ∧ (g k c r).2.2 = (g' k c r).2.2) :
    ∀ (ks : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      (QPBXLab.spineO g a ks p r).1 = (QPBXLab.spineO g' a ks p r).1 →
        (∀ k ∈ ks, Q k) ∧ (QPBXLab.spineO g a ks p r).2.2 = (QPBXLab.spineO g' a ks p r).2.2 := by
  intro ks
  induction ks with
  | nil => intro p r _; simp [QPBXLab.spineO]
  | cons k ks ih =>
    intro p r h
    simp only [QPBXLab.spineO] at h ⊢
    have hnode := (List.cons.inj h).1
    have hk := (Flow.node.inj hnode).2.2.1
    obtain ⟨h1, h2⟩ := List.append_inj hk (hL k _ _)
    obtain ⟨hQ, hrun⟩ := hI k _ _ h1
    rw [hrun] at h2 ⊢
    obtain ⟨hq, hr⟩ := ih _ _ h2
    refine ⟨?_, hr⟩
    intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact hQ
    · exact hq k' hk'

end Parts

/-! ## 4. The encoder, unfolded at a word -/

section Enc
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

/-- The anchors of the factors of a word. -/
def ancW (c : ℤ) (S0 : Finset (Fin L)) (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L))
    (as : Fin m → LEx L) : Fin (m + 1) → ℤ := fun j =>
  Fin.cases (if h : (img S0).Nonempty then (img S0).min' h else (QPBXW3.anch a0).getD c)
    (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
      else (QPBXW3.anch (as k)).getD c) j

/-- The reaches of the factors of a word. -/
def rchW (U : Finset ℤ) (S0 : Finset (Fin L)) (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L))
    (as : Fin m → LEx L) : Fin (m + 1) → Finset ℤ := fun j =>
  Fin.cases (img S0 ∪ reachF U a0) (fun k => img (S k) ∪ reachF U (as k)) j

/-- The contact order of a word. -/
def edgeW {m : ℕ} (sd : ℕ → Bool) (rch : Fin (m + 1) → Finset ℤ) :
    Fin (m + 1) → Fin (m + 1) → Bool := fun j j' =>
  decide (j ≠ j') && decide (rch j ∩ rch j').Nonempty && pbF sd j.val j'.val

/-- The factors of a word. -/
def facW (U : Finset ℤ) (g : Gd) (pos : List ℕ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) : Fin (m + 1) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool) :=
  fun j =>
    Fin.cases
      (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
        (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flF plusAt val keep U g a0 (pos ++ [0]) c'' r'')
        fun _ => [])
      (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
        (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
        (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => flF plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
      j

theorem flF_word (U : Finset ℤ) (g : Gd) (c0 : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : LEx L) (m : ℕ) (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    flF plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r =
      (hdrF g pos m ++ (QPBXLab.spineO (facW plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (ancW c S0 a0 S as)
          (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchW U S0 a0 S as)) (ancW c S0 a0 S as))
          c r).1,
        hdrF g pos m ++ (QPBXLab.spineO (facW plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (ancW c S0 a0 S as)
          (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchW U S0 a0 S as)) (ancW c S0 a0 S as))
          c r).2.1,
        (QPBXLab.spineO (facW plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (ancW c S0 a0 S as)
          (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchW U S0 a0 S as)) (ancW c S0 a0 S as))
          c r).2.2) := by
  rw [flF]
  rfl

/-- **No orientation marker at the top level of a pass.** -/
theorem flF_noMk (U : Finset ℤ) (g : Gd) (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    QPBXLab.mkO ∉ (flF plusAt val keep U g τ pos c r).1 := by
  cases τ with
  | opq e =>
      rw [flF]
      simp only [List.mem_singleton]
      exact fun h => QPBXLabInj.portOf_ne_mkO _ _ h.symm
  | un k S z z' a =>
      rw [flF]
      cases k with
      | conj T =>
          simp only [unF]
          rw [conjF_fst]
          simp only [List.mem_append, not_or]
          exact ⟨⟨portsG_noMk _ _ _, slotF_noMk _ _ _ _ _ _ _ _⟩, portsG_noMk _ _ _⟩
      | _ => exact slotF_noMk _ _ _ _ _ _ _ _
  | word c0 S0 z0 z0' a0 m S z z' as =>
      rw [flF_word]
      simp only [List.mem_append, not_or]
      exact ⟨hdrF_noMk _ _ _, QPBXLabInj.spineO_noMk _ _ _ _ _⟩

/-- **Both passes have the same top-level length.** -/
theorem flF_len (U : Finset ℤ) (g : Gd) (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    (flF plusAt val keep U g τ pos c r).1.length = (flF plusAt val keep U g τ pos c r).2.1.length := by
  cases τ with
  | opq e => rw [flF]
  | un k S z z' a =>
      rw [flF]
      cases k with
      | conj T =>
          simp only [unF, conjF, List.length_append]
          rw [slotF_fst_length, slotF_snd_length]
      | _ => simp only [unF]; rw [slotF_fst_length, slotF_snd_length]
  | word c0 S0 z0 z0' a0 m S z z' as =>
      rw [flF_word]
      simp only [List.length_append]
      rw [QPBXLabInj.spineO_fst_length_snd]

end Enc

/-! ## 5. Decoding a unary node and a word -/

section Dec
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep keep' : SInfo L → KRow → Bool)

/-- The slot of a unary node. -/
theorem flF_slot_inj (U : Finset ℤ) (g g' : Gd) (pos : List ℕ) (k : UKind L) (S : Finset (Fin L))
    (z z' u u' : Config L) (a b : LEx L) (Q : Prop)
    (hz : z ∈ labs S) (hz' : z' ∈ labs S) (hu : u ∈ labs S) (hu' : u' ∈ labs S)
    (hI : ∀ c r, (flF plusAt val keep U g a (pos ++ [0]) c r).1 =
        (flF plusAt val keep' U g' b (pos ++ [0]) c r).1 →
      Q ∧ (flF plusAt val keep U g a (pos ++ [0]) c r).2.2 =
        (flF plusAt val keep' U g' b (pos ++ [0]) c r).2.2)
    (c : ℤ) (r : ℤ → Bool)
    (h : (slotF (g.ori pos) c r (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flF plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z')).1 =
        (slotF (g'.ori pos) c r (img S) (tgt S u (slotPlus plusAt k)) (tgt S u' (slotPlus plusAt k))
          (fun c' r' => flF plusAt val keep' U g' b (pos ++ [0]) c' r')
          (nodeRows plusAt val keep' k u u')).1) :
    (z = u ∧ z' = u' ∧ Q) ∧
      (slotF (g.ori pos) c r (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flF plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z')).2.2 =
        (slotF (g'.ori pos) c r (img S) (tgt S u (slotPlus plusAt k)) (tgt S u' (slotPlus plusAt k))
          (fun c' r' => flF plusAt val keep' U g' b (pos ++ [0]) c' r')
          (nodeRows plusAt val keep' k u u')).2.2 := by
  obtain ⟨e1, e2, hQ, hr⟩ := slotF_inj _ _ c r (img S) _ _ _ _ (tgt_sub _ _ _) (tgt_sub _ _ _)
    (tgt_sub _ _ _) (tgt_sub _ _ _) _ _ _ _ Q
    (fun c r => flF_noMk plusAt val keep U g a _ c r)
    (fun c r => flF_noMk plusAt val keep' U g' b _ c r) hI h
  exact ⟨⟨tgt_inj S _ _ _ hz hu e1, tgt_inj S _ _ _ hz' hu' e2, hQ⟩, hr⟩

/-- **Decoding a unary node** (any kind, any two guides). -/
theorem flF_un_inj (U : Finset ℤ) (g g' : Gd) (pos : List ℕ) (k : UKind L) (S : Finset (Fin L))
    (z z' u u' : Config L) (a b : LEx L) (Q : Prop)
    (hz : z ∈ labs S) (hz' : z' ∈ labs S) (hu : u ∈ labs S) (hu' : u' ∈ labs S)
    (hI : ∀ c r, (flF plusAt val keep U g a (pos ++ [0]) c r).1 =
        (flF plusAt val keep' U g' b (pos ++ [0]) c r).1 →
      Q ∧ (flF plusAt val keep U g a (pos ++ [0]) c r).2.2 =
        (flF plusAt val keep' U g' b (pos ++ [0]) c r).2.2)
    (c : ℤ) (r : ℤ → Bool)
    (h : (flF plusAt val keep U g (.un k S z z' a) pos c r).1 =
      (flF plusAt val keep' U g' (.un k S u u' b) pos c r).1) :
    z = u ∧ z' = u' ∧ Q ∧
      (flF plusAt val keep U g (.un k S z z' a) pos c r).2.2 =
        (flF plusAt val keep' U g' (.un k S u u' b) pos c r).2.2 := by
  rw [flF, flF] at h ⊢
  have hs := flF_slot_inj plusAt val keep keep' U g g' pos k S z z' u u' a b Q hz hz' hu hu' hI c
  cases k with
  | conj T =>
      simp only [unF] at h ⊢
      obtain ⟨⟨e1, e2, hQ⟩, hr⟩ := conjF_inj T U _ _ _ _ c r _ _ (z = u ∧ z' = u' ∧ Q)
        (fun r0 => slotF_shape _ _ _ _ _ _ _ _) (fun r0 => slotF_shape _ _ _ _ _ _ _ _)
        (fun r0 hh => hs r0 hh) h
      exact ⟨e1, e2, hQ, hr⟩
  | _ =>
      simp only [unF] at h ⊢
      obtain ⟨⟨e1, e2, hQ⟩, hr⟩ := hs r h
      exact ⟨e1, e2, hQ, hr⟩

/-- **Decoding a word** (any two guides): header, then the spine in the common visiting order. -/
theorem flF_word_inj (U : Finset ℤ) (g g' : Gd) (pos : List ℕ) (c0 : ℝ) (S0 : Finset (Fin L))
    (z0 z0' u0 u0' : Config L) (a0 b0 : LEx L) (m : ℕ) (S : Fin m → Finset (Fin L))
    (z z' u u' : Fin m → Config L) (as bs : Fin m → LEx L) (Q0 : Prop) (Q : Fin m → Prop)
    (hz0 : z0 ∈ labs S0) (hz0' : z0' ∈ labs S0) (hu0 : u0 ∈ labs S0) (hu0' : u0' ∈ labs S0)
    (hz : ∀ k, z k ∈ labs (S k)) (hz' : ∀ k, z' k ∈ labs (S k))
    (hu : ∀ k, u k ∈ labs (S k)) (hu' : ∀ k, u' k ∈ labs (S k))
    (hanch0 : QPBXW3.anch a0 = QPBXW3.anch b0) (hanch : ∀ k, QPBXW3.anch (as k) = QPBXW3.anch (bs k))
    (hr0 : reachF U a0 = reachF U b0) (hr : ∀ k, reachF U (as k) = reachF U (bs k))
    (hI0 : ∀ c r, (flF plusAt val keep U g a0 (pos ++ [0]) c r).1 =
        (flF plusAt val keep' U g' b0 (pos ++ [0]) c r).1 →
      Q0 ∧ (flF plusAt val keep U g a0 (pos ++ [0]) c r).2.2 =
        (flF plusAt val keep' U g' b0 (pos ++ [0]) c r).2.2)
    (hIk : ∀ k c r, (flF plusAt val keep U g (as k) (pos ++ [k.val + 1]) c r).1 =
        (flF plusAt val keep' U g' (bs k) (pos ++ [k.val + 1]) c r).1 →
      Q k ∧ (flF plusAt val keep U g (as k) (pos ++ [k.val + 1]) c r).2.2 =
        (flF plusAt val keep' U g' (bs k) (pos ++ [k.val + 1]) c r).2.2)
    (c : ℤ) (r : ℤ → Bool)
    (h : (flF plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r).1 =
      (flF plusAt val keep' U g' (.word c0 S0 u0 u0' b0 m S u u' bs) pos c r).1) :
    z0 = u0 ∧ z0' = u0' ∧ Q0 ∧ z = u ∧ z' = u' ∧ (∀ k, Q k) ∧
      (flF plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r).2.2 =
        (flF plusAt val keep' U g' (.word c0 S0 u0 u0' b0 m S u u' bs) pos c r).2.2 := by
  rw [flF_word, flF_word] at h ⊢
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
      · simp only [facW, Fin.cases_zero]; rw [slotF_fst_length, slotF_fst_length]
      · simp only [facW, Fin.cases_succ]; rw [collF_fst_length, collF_fst_length])
    (fun j c' r' hh => by
      revert hh
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [facW, Fin.cases_zero, Qj]
        intro hh
        obtain ⟨e1, e2, hQ, hr⟩ := slotF_inj _ _ c' r' (img S0) _ _ _ _ (tgt_sub _ _ _)
          (tgt_sub _ _ _) (tgt_sub _ _ _) (tgt_sub _ _ _) _ _ _ _ Q0
          (fun c r => flF_noMk plusAt val keep U g a0 _ c r)
          (fun c r => flF_noMk plusAt val keep' U g' b0 _ c r) hI0 hh
        exact ⟨⟨tgt_inj _ _ _ _ hz0 hu0 e1, tgt_inj _ _ _ _ hz0' hu0' e2, hQ⟩, hr⟩
      · simp only [facW, Fin.cases_succ, Qj]
        intro hh
        obtain ⟨e1, e2, hQ, hr⟩ := collF_inj _ _ _ _ c' r' (img (S k)) _ _ _ _ (tgt_sub _ _ _)
          (tgt_sub _ _ _) (tgt_sub _ _ _) (tgt_sub _ _ _) _ _ (Q k)
          (fun c r => flF_noMk plusAt val keep U g (as k) _ c r)
          (fun c r => flF_noMk plusAt val keep' U g' (bs k) _ c r) (hIk k) hh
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

end QPBXEncFInj
