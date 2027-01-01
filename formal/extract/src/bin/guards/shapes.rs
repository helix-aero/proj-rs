//! What a type says of a place: an array of a known size, a list, or neither.

use std::collections::{BTreeMap, BTreeSet};

use syn::{BinOp, Expr, GenericArgument, PathArguments, Type};

use super::{ident, literal, plain, Place};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Shape {
    Array(usize, Box<Shape>),
    /// A slice behind a reference: its length cannot change.
    Slice(Box<Shape>),
    Vector(Box<Shape>),
    Other,
}

impl Shape {
    pub fn of(ty: &Type, number: &dyn Fn(&Expr) -> Option<usize>) -> Shape {
        match ty {
            // Another slice can be put behind a `&mut` of a reference.
            Type::Reference(t) if t.mutability.is_some() && is_reference(&t.elem) => Shape::of(&t.elem, number).lent(),
            Type::Reference(t) => Shape::of(&t.elem, number),
            Type::Paren(t) => Shape::of(&t.elem, number),
            Type::Group(t) => Shape::of(&t.elem, number),
            Type::Slice(t) => Shape::Slice(Box::new(Shape::of(&t.elem, number))),
            Type::Array(t) => {
                let inner = Box::new(Shape::of(&t.elem, number));
                number(&t.len).map_or(Shape::Slice(inner.clone()), |n| Shape::Array(n, inner))
            }
            Type::Path(t) if t.qself.is_none() && t.path.segments.len() == 1 && t.path.segments[0].ident == "Vec" => {
                match &t.path.segments[0].arguments {
                    PathArguments::AngleBracketed(list) => match list.args.first() {
                        Some(GenericArgument::Type(t)) => Shape::Vector(Box::new(Shape::of(t, number))),
                        _ => Shape::Other,
                    },
                    _ => Shape::Other,
                }
            }
            _ => Shape::Other,
        }
    }

    /// What is behind a `&mut`: a slice there may be exchanged for another.
    pub fn lent(self) -> Shape {
        match self {
            Shape::Slice(inner) => Shape::Vector(inner),
            shape => shape,
        }
    }

    fn inner(&self) -> Option<&Shape> {
        match self {
            Shape::Array(_, inner) | Shape::Slice(inner) | Shape::Vector(inner) => Some(inner),
            Shape::Other => None,
        }
    }

    pub fn is_list(&self) -> bool {
        *self != Shape::Other
    }
}

fn is_reference(ty: &Type) -> bool {
    match ty {
        Type::Reference(_) => true,
        Type::Paren(t) => is_reference(&t.elem),
        Type::Group(t) => is_reference(&t.elem),
        _ => false,
    }
}

/// A number the compiler knows: sums, products and casts of literals and of what `named` gives.
pub fn constant(expr: &Expr, named: &dyn Fn(&str) -> Option<usize>) -> Option<usize> {
    match plain(expr) {
        Expr::Binary(e) => {
            let (a, b) = (constant(&e.left, named)?, constant(&e.right, named)?);
            match e.op {
                BinOp::Add(_) => a.checked_add(b),
                BinOp::Sub(_) => a.checked_sub(b),
                BinOp::Mul(_) => a.checked_mul(b),
                BinOp::Div(_) => a.checked_div(b),
                _ => None,
            }
        }
        Expr::Cast(e) => constant(&e.expr, named).filter(|n| *n < 128 && !matches!(&*e.ty, Type::Path(t) if t.path.is_ident("f64") || t.path.is_ident("f32"))),
        e => literal(e).or_else(|| named(&ident(e)?)),
    }
}

/// The constants a file sees, those of the whole crate under the names it does not define, and the fields of the crate's types. A
/// name with two values, or two types, has none.
#[derive(Default, Clone)]
pub struct Table {
    pub numbers: BTreeMap<String, usize>,
    pub shapes: BTreeMap<String, Shape>,
    pub fields: BTreeMap<String, Shape>,
    /// What the functions give back, and what is in the `Result` or the `Option` they give back.
    pub outputs: BTreeMap<String, (Shape, Option<Shape>)>,
}

impl Table {
    /// The shape of a place that starts at `named`.
    pub fn shape(&self, named: &BTreeMap<String, Shape>, place: &Place) -> Option<Shape> {
        let constant = |name: &String| !name.contains(char::is_lowercase);
        let mut shape = named.get(&place.0[0]).or_else(|| self.shapes.get(&place.0[0]).filter(|_| constant(&place.0[0]))).cloned();
        for part in &place.0[1..] {
            shape = if part.starts_with('[') { shape?.inner().cloned() } else { self.fields.get(part).cloned() };
        }
        shape
    }
}

pub fn only<T: Clone + Ord>(all: &BTreeMap<String, BTreeSet<Option<T>>>) -> BTreeMap<String, T> {
    let one = |values: &BTreeSet<Option<T>>| if values.len() == 1 { values.first()?.clone() } else { None };
    all.iter().filter_map(|(name, values)| Some((name.clone(), one(values)?))).collect()
}
