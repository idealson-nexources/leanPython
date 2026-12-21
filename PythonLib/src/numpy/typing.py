from numpy import ndarray


class _NDArray:
    def __class_getitem__(cls, item):
        return ndarray


NDArray = _NDArray
ArrayLike = DTypeLike = object
