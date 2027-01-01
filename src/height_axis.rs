//! The third letter of `+axis=`, which the CRS read from a PROJ string does not keep.

/// The direction of the third axis of a CRS.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeightAxis {
    /// A height: `+axis=enu`.
    Up,
    /// A depth: `+axis=end`.
    Down,
}

impl HeightAxis {
    /// `definition` with a third axis up, and the axis that the third letter of its `+axis=` names. The
    /// CRS read from a PROJ string keeps the first two letters only.
    #[must_use]
    pub fn split(definition: &str) -> (Self, String) {
        let bare = |word: &str| word.trim_start_matches('+').to_owned();
        let words: Vec<&str> = definition.split(' ').collect();
        let is_a_step = |word: &str| matches!(bare(word).as_str(), "step" | "proj=axisswap");
        // verus-mirror:start height_axis_is_down
        let is_down = |word: &str| {
            bare(word)
                .strip_prefix("axis=")
                .is_some_and(|axis| axis.len() == 3 && axis.ends_with('d'))
        };
        // verus-mirror:end height_axis_is_down
        if !words.iter().any(|word| bare(word).starts_with("proj="))
            || words.iter().any(|word| is_a_step(word))
            || !words.iter().any(|word| is_down(word))
        {
            return (Self::Up, definition.to_owned());
        }
        let up = words
            .iter()
            .map(|word| {
                // verus-mirror:start height_axis_turned_up
                if is_down(word) {
                    format!("{}u", &word[..word.len() - 1])
                } else {
                    (*word).to_owned()
                }
                // verus-mirror:end height_axis_turned_up
            })
            .collect::<Vec<_>>()
            .join(" ");
        (Self::Down, up)
    }

    /// The height of a value of this axis, and the value of this axis of a height.
    #[must_use]
    pub fn apply(self, z: f64) -> f64 {
        match self {
            Self::Up => z,
            Self::Down => 0.0 - z,
        }
    }
}

#[cfg(kani)]
#[path = "../formal/kani/height_axis.rs"]
mod kani_proofs;
