use super::*;

impl Context {
    pub(crate) fn for_proof() -> Self {
        Self {
            settings: Settings::BUILT_IN,
        }
    }
}
