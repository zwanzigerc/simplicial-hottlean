/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import HoTTLean.Frontend.Commands

/-!
Function extensionality `funext₀₀` derived in HoTTLean's frontend from univalence, in the theory
`uaderiv` whose only axiom is `univalence`. `ExactDerived` compares the derivation with the
extracted expressions. `scripts/check_frontend.py` does not run this file.

The definitions from `isSection₀₀` to `Identity.toEquiv₀₀` and the statement of `funext₀₀`
reproduce HoTTLean's `test/hott0.lean`, lines 9–51, at 31133dd5b25226ea897f8aa5e2e43b61392459eb
(Apache 2.0), in the theory `uaderiv`.
-/

noncomputable section
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option maxRecDepth 8192

declare_theory uaderiv

namespace Derived

uaderiv def isSection₀₀ {A B : Type} (f : A → B) (g : B → A) : Type :=
  ∀ (a : A), Identity (g (f a)) a

uaderiv def isEquiv₀₀ {A B : Type} (f : A → B) : Type :=
  Σ (g : B → A),
    Σ (h : B → A),
      Σ (_ : isSection₀₀ f g),
        isSection₀₀ h f

uaderiv def happly {A : Type} {B : A → Type} {f g : (a : A) → B a} :
    Identity f g → (a : A) → Identity (f a) (g a) :=
  fun h _ => h.rec .rfl₀
uaderiv def isSection₁₀ {A : Type 1} {B : Type} (f : A → B) (g : B → A) : Type 1 :=
  ∀ (a : A), Identity (g (f a)) a

uaderiv def isSection₀₁ {A : Type} {B : Type 1} (f : A → B) (g : B → A) : Type :=
  ∀ (a : A), Identity (g (f a)) a

uaderiv def isEquiv₁₀ {A : Type 1} {B : Type} (f : A → B) : Type 1 :=
  Σ (g : B → A),
    Σ (h : B → A),
      Σ (_ : isSection₁₀ f g),
        isSection₀₁ h f

uaderiv def transport₀ {A B : Type} (h : Identity A B) (a : A) : B :=
  h.rec a

uaderiv def isEquiv₀₀_transport₀ {A B : Type} (h : Identity A B) : isEquiv₀₀ (transport₀ h) :=
  h.rec ⟨fun a => a, fun a => a, fun _ => .rfl₀, fun _ => .rfl₀⟩

uaderiv def Identity.toEquiv₀₀ {A B : Type} : Identity A B → Σ (f : A → B), isEquiv₀₀ f :=
  fun h => ⟨transport₀ h, isEquiv₀₀_transport₀ h⟩

uaderiv axiom univalence (A B : Type) : isEquiv₁₀ (@Identity.toEquiv₀₀ A B)

uaderiv def Contr (X : Type) : Type :=
  Σ (x : X), ∀ y, Identity x y

uaderiv def singleton (X : Type) (x : X) : Contr (Σ y, Identity x y) :=
  ⟨⟨x, .rfl₀⟩, fun z =>
    @Identity.rec X x (fun y h => Identity (⟨x, .rfl₀⟩ : Σ y, Identity x y) ⟨y, h⟩)
      .rfl₀ z.1 z.2⟩

uaderiv def ap {X Y : Type} (f : X → Y) {x y : X} (p : Identity x y) :
    Identity (f x) (f y) := p.rec .rfl₀

uaderiv def retract {X Y : Type} (r : X → Y) (s : Y → X)
    (h : ∀ y, Identity (r (s y)) y) (c : Contr X) : Contr Y :=
  ⟨r c.1, fun y => (ap r (c.2 (s y))).trans₀ (h y)⟩

uaderiv def Post (X Y : Type) (e : Σ (p : X → Y), isEquiv₀₀ p) : Type 1 :=
  ∀ (Z : Type) (g : Z → Y), Contr (Σ (k : Z → X), Identity g (fun z => e.1 (k z)))

uaderiv def postPath (X Y : Type) (p : Identity X Y) : Post X Y (Identity.toEquiv₀₀ p) :=
  @Identity.rec Type X (fun Y p => Post X Y (Identity.toEquiv₀₀ p))
    (fun Z g => singleton (Z → X) g) Y p

uaderiv def applyPost (X Y : Type) (e : Σ (p : X → Y), isEquiv₀₀ p)
    (j : Identity X Y → Σ (p : X → Y), isEquiv₀₀ p)
    (q : ∀ a, Post X Y (j a)) (u : isEquiv₁₀ j) : Post X Y e :=
  @Identity.rec _ (j (u.2.1 e)) (fun v _ => Post X Y v)
    (q (u.2.1 e)) e (u.2.2.2 e)

uaderiv def post (X Y : Type) (e : Σ (p : X → Y), isEquiv₀₀ p) : Post X Y e :=
  applyPost X Y e (@Identity.toEquiv₀₀ X Y) (postPath X Y) (univalence X Y)

uaderiv def projEquiv (A : Type) (B : A → Type) (c : ∀ a, Contr (B a)) :
    isEquiv₀₀ (fun z : Σ a, B a => z.1) :=
  ⟨fun a => ⟨a, (c a).1⟩, fun a => ⟨a, (c a).1⟩,
    fun z => ap (fun y : B z.1 => (⟨z.1, y⟩ : Σ a, B a)) ((c z.1).2 z.2),
    fun _ => .rfl₀⟩

uaderiv def fromGraph (A : Type) (B : A → Type)
    (s : Σ (k : A → Σ a, B a), Identity (fun a => a) (fun a => (k a).1)) :
    (a : A) → B a :=
  fun a => @Identity.rec A a (fun x _ => B x → B a)
    (fun t => t) (s.1 a).1 (happly s.2 a) (s.1 a).2

uaderiv def weakFunext (A : Type) (B : A → Type) (c : ∀ a, Contr (B a)) :
    Contr ((a : A) → B a) :=
  retract (fromGraph A B) (fun f => ⟨fun a => ⟨a, f a⟩, .rfl₀⟩) (fun _ => .rfl₀)
    (post (Σ a, B a) A ⟨fun z => z.1, projEquiv A B c⟩ A (fun x => x))

uaderiv def Total {A : Type} {B : A → Type} (f : (a : A) → B a) : Type :=
  Σ (g : (a : A) → B a), ∀ a, Identity (f a) (g a)

uaderiv def totalContr {A : Type} {B : A → Type} (f : (a : A) → B a) : Contr (Total f) :=
  retract (fun k : (a : A) → Σ b : B a, Identity (f a) b =>
      (⟨fun a => (k a).1, fun a => (k a).2⟩ : Total f))
    (fun z a => ⟨z.1 a, z.2 a⟩) (fun _ => .rfl₀)
    (weakFunext A (fun a => Σ b : B a, Identity (f a) b) (fun a => singleton (B a) (f a)))

uaderiv def cancel {X : Type} {x y : X} (p : Identity x y) :
    Identity (p.symm₀.trans₀ p) (.rfl₀ : Identity y y) :=
  @Identity.rec X x (fun y q => Identity (q.symm₀.trans₀ q) (.rfl₀ : Identity y y))
    .rfl₀ y p

uaderiv def paths {X : Type} (c : Contr X) (x y : X) : Identity x y :=
  (c.2 x).symm₀.trans₀ (c.2 y)

uaderiv def base {A : Type} {B : A → Type} (f : (a : A) → B a) : Total f :=
  ⟨f, fun _ => .rfl₀⟩

uaderiv def ext {A : Type} {B : A → Type} {f g : (a : A) → B a} (c : Contr (Total f))
    (h : ∀ a, Identity (f a) (g a)) : Identity f g :=
  ap (fun z : Total f => z.1) (paths c (base f) ⟨g, h⟩)

uaderiv def left {A : Type} {B : A → Type} {f g : (a : A) → B a} (c : Contr (Total f))
    (p : Identity f g) : Identity (ext c (happly p)) p :=
  @Identity.rec _ f (fun _ q => Identity (ext c (happly q)) q)
    (ap (fun q : Identity (base f) (base f) => ap (fun z : Total f => z.1) q)
      (cancel (c.2 (base f)))) g p

uaderiv def right {A : Type} {B : A → Type} {f g : (a : A) → B a} (c : Contr (Total f))
    (h : ∀ a, Identity (f a) (g a)) : Identity (happly (ext c h)) h :=
  @Identity.rec (Total f) (base f)
    (fun z q => Identity (happly (ap (fun w : Total f => w.1) q)) z.2)
    .rfl₀ ⟨g, h⟩ (paths c (base f) ⟨g, h⟩)

uaderiv def strong {A : Type} {B : A → Type} (f g : (a : A) → B a) (c : Contr (Total f)) :
    isEquiv₀₀ (@happly _ _ f g) :=
  ⟨ext c, ext c, left c, right c⟩

uaderiv def funext₀₀ {A : Type} {B : A → Type} (f g : (a : A) → B a) :
    isEquiv₀₀ (@happly _ _ f g) :=
  strong f g (totalContr f)

end Derived

#check Derived.funext₀₀
#print axioms Derived.funext₀₀
